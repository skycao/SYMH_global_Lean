/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Heat.IteratedCovariantKernelComparison

import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.RoughBackgroundCurvedSourceLpGeneral
import YangMillsGlobal.YMFlow.RoughBackgroundCurvedTerminalLpGeneral

/-! # Curved heat Duhamel bounds on a smooth Yang–Mills background

Internal spatial `Lᵖ` and weighted Volterra estimates for the adjoint one-form kernel
of `Δ + 2F` (TeX L6357–6365 and the curved comparison in L6688–6698).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal. Spatial `Lᵖ` smoothing of a curved kernel at terminal order zero or one.
The curvature norm on the prefix ending at `t₀` is controlled by the full-horizon loss. -/
theorem eventually_exists_curvedHeat_terminal_sliceLp_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ j : ℕ, j ≤ 1 → ∃ C : ℝ, 0 < C ∧
      ∀ {s t t₀ T : ℝ}, 0 < s → s < t → t ≤ t₀ → t₀ ≤ T → t - s ≤ 1 →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T) B →
      ∀ {q : OperatorKernel (OneFormVal 𝔤)}, IsCovHeatKernelCurv S S.bracket T B q →
      ∀ (w : List (Fin 2)), w.length = j →
      ∀ (f : C(Torus2, OneFormVal 𝔤)) {p : ℝ≥0∞},
      1 ≤ p →
      eLpNorm (fun x => ∫ y, covariantDerivativeKernelWord (oneFormAct S.bracket) (B t)
        (q s y t) w x (f y)) p volume ≤
          ENNReal.ofReal (C * (t - s) ^ (-(j : ℝ) / 2)) *
            gronwallPertLoss S C₀ T B 1 * eLpNorm f p volume :=
  eventually_exists_curvedHeat_terminal_sliceLp_le_of_act
    S S.bracket S.bracket_act S.inner_bracket_left

/-- Internal. A terminal derivative of a positive-lag curved kernel integral is the integral
of the corresponding terminal kernel word. -/
theorem curvedHeat_terminalCovD_integral_eq (S : YMHSetting n 𝔤 V) {s t T : ℝ}
    (hs : 0 < s) (hst : s < t) (htT : t ≤ T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B) {q : OperatorKernel (OneFormVal 𝔤)}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (f : C(Torus2, OneFormVal 𝔤))
    (i : Fin 2) (x : Torus2) :
    covD (oneFormAct S.bracket) (B t) i (fun z => ∫ y, q s y t z (f y)) x =
      ∫ y, covariantDerivativeKernelWord (oneFormAct S.bracket) (B t) (q s y t) [i] x (f y) :=
  curvedHeat_terminalCovD_integral_eq_of_act S S.bracket hs hst htT hB hq f i x

/-- Internal. Weighted curved Duhamel estimate for a lower-order forcing of time order `β`.
The empty word gives the values. A singleton gives the integral of the terminal derivative. -/
theorem eventually_exists_curvedHeat_terminalDuhamelLp_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ {β : ℝ}, β < 3 / 4 → ∀ j : ℕ, j ≤ 1 → ∃ C : ℝ, 0 < C ∧
      ∀ {t t₀ T : ℝ}, 0 < t → t ≤ t₀ → t₀ ≤ T → t ≤ 1 →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T) B →
      ∀ {q : OperatorKernel (OneFormVal 𝔤)}, IsCovHeatKernelCurv S S.bracket T B q →
      ∀ (w : List (Fin 2)), w.length = j → ∀ {α : ℝ}, α ∈ Icc 0 (1 / 2) →
      ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ {N : ℝ}, 0 ≤ N →
      ∀ {f : ℝ → Torus2 → OneFormVal 𝔤},
      ContinuousOn (Function.uncurry f) (Ioo 0 t ×ˢ univ) →
      (∀ s ∈ Ioo 0 t, eLpNorm (f s) p volume ≤ ENNReal.ofReal (N * s ^ (-(α / 2 + β)))) →
      let row (s : ℝ) (x : Torus2) :=
        ∫ y, covariantDerivativeKernelWord (oneFormAct S.bracket) (B t) (q s y t) w x (f s y)
      (∀ᵐ x ∂(volume : Measure Torus2), IntervalIntegrable (fun s => row s x) volume 0 t) ∧
        ENNReal.ofReal (t ^ (α / 2 + (j : ℝ) / 2)) *
            eLpNorm (fun x => ∫ s in 0..t, row s x) p volume ≤
          ENNReal.ofReal (C * t ^ (1 - β)) * gronwallPertLoss S C₀ T B 1 * ENNReal.ofReal N :=
  eventually_exists_curvedHeat_terminalDuhamelLp_le_of_act
    S S.bracket S.bracket_act S.inner_bracket_left

/-- Internal. Weighted curved Duhamel bound for a covariant source divergence in direction
`i`, with the derivative transferred to the kernel using covariant integration by parts. -/
theorem eventually_exists_curvedHeat_sourceDuhamelLp_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ {κ : ℝ}, κ < 1 / 2 → ∃ C : ℝ, 0 < C ∧
      ∀ {t t₀ T : ℝ}, 0 < t → t ≤ t₀ → t₀ ≤ T → t ≤ 1 →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T) B →
      ∀ {q : OperatorKernel (OneFormVal 𝔤)}, IsCovHeatKernelCurv S S.bracket T B q →
      ∀ (i : Fin 2) {α : ℝ}, α ∈ Icc 0 (1 / 2) →
      ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ {N : ℝ}, 0 ≤ N →
      ∀ {f : ℝ → Torus2 → OneFormVal 𝔤},
      ContDiffOn ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2))
        (Ioo 0 t ×ˢ univ) →
      (∀ s ∈ Ioo 0 t, eLpNorm (f s) p volume ≤
        ENNReal.ofReal (N * s ^ (-(α / 2 + κ / 2)))) →
      let row (s : ℝ) (x : Torus2) :=
        ∫ y, q s y t x (covD (oneFormAct S.bracket) (B s) i (f s) y)
      (∀ᵐ x ∂(volume : Measure Torus2), IntervalIntegrable (fun s => row s x) volume 0 t) ∧
        ENNReal.ofReal (t ^ (α / 2)) * eLpNorm (fun x => ∫ s in 0..t, row s x) p volume ≤
          ENNReal.ofReal (C * t ^ ((1 - κ) / 2)) *
            gronwallPertLoss S C₀ T B 1 * ENNReal.ofReal N :=
  eventually_exists_curvedHeat_sourceDuhamelLp_le_of_act
    S S.bracket S.bracket_act S.inner_bracket_left

/-- Internal. Weighted curved Duhamel bound for the sum of the two source divergence
directions, with a single curvature loss for both. -/
theorem eventually_exists_curvedHeat_divergenceDuhamelLp_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ {κ : ℝ}, κ < 1 / 2 → ∃ C : ℝ, 0 < C ∧
      ∀ {t t₀ T : ℝ}, 0 < t → t ≤ t₀ → t₀ ≤ T → t ≤ 1 →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T) B →
      ∀ {q : OperatorKernel (OneFormVal 𝔤)}, IsCovHeatKernelCurv S S.bracket T B q →
      ∀ {α : ℝ}, α ∈ Icc 0 (1 / 2) → ∀ {p : ℝ≥0∞}, 1 ≤ p →
      ∀ {N : Fin 2 → ℝ}, (∀ i, 0 ≤ N i) → ∀ {f : Fin 2 → ℝ → Torus2 → OneFormVal 𝔤},
      (∀ i, ContDiffOn ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) => f i z.1 (torusProj z.2))
        (Ioo 0 t ×ˢ univ)) →
      (∀ i, ∀ s ∈ Ioo 0 t, eLpNorm (f i s) p volume ≤
        ENNReal.ofReal (N i * s ^ (-(α / 2 + κ / 2)))) →
      let row (s : ℝ) (x : Torus2) :=
        ∫ y, q s y t x (∑ i : Fin 2, covD (oneFormAct S.bracket) (B s) i (f i s) y)
      (∀ᵐ x ∂(volume : Measure Torus2), IntervalIntegrable (fun s => row s x) volume 0 t) ∧
        ENNReal.ofReal (t ^ (α / 2)) * eLpNorm (fun x => ∫ s in 0..t, row s x) p volume ≤
          ENNReal.ofReal (C * t ^ ((1 - κ) / 2)) *
            gronwallPertLoss S C₀ T B 1 * ENNReal.ofReal (N 0 + N 1) :=
  eventually_exists_curvedHeat_divergenceDuhamelLp_le_of_act
    S S.bracket S.bracket_act S.inner_bracket_left

end YangMillsGlobal.Proofs

end
