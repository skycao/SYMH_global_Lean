/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.SmoothData.TimeScale2

import YangMillsGlobal.YMFlow.SmoothUniqueness

/-!
# Provider for the frozen anchor `timeScale2_eq_v1`

Smooth flow uniqueness on each compact interval makes the dissipation integral
independent of the global witness.

This module is quarantined while the anchor is `DRAFT_SORRY`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem isYMFlowOn_Icc_of_smooth (S : YMHSetting n 𝔤 V)
    {A : Torus2 → OneFormVal 𝔤} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsSmoothYMFlowFrom S A B) (t : ℝ) : IsYMFlowOn S (Icc 0 t) B := by
  have hsub : Icc (0 : ℝ) t ⊆ Ici 0 := fun _ hs => hs.1
  exact ⟨hB.1.1.mono (prod_mono hsub Subset.rfl),
    fun s hs => hB.1.2 s (interior_mono hsub hs)⟩

theorem timeScale2_eq (S : YMHSetting n 𝔤 V) (ε₀ : ℝ) {A : Torus2 → OneFormVal 𝔤}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsSmoothYMFlowFrom S A B) :
    timeScale2 S ε₀ A =
      ⨅ (t : ℝ) (_ : 0 < t ∧ ENNReal.ofReal (ε₀ * t⁻¹ * Real.log t⁻¹) ≤
          2 * ∫⁻ s in Set.Icc (0 : ℝ) t, ∫⁻ x, ‖covDivCurvature S (B s) x‖ₑ ^ 2),
        ENNReal.ofReal t := by
  let deficit (D : ℝ → Torus2 → OneFormVal 𝔤) (t : ℝ) : ℝ≥0∞ :=
    ∫⁻ s in Icc (0 : ℝ) t, ∫⁻ x, ‖covDivCurvature S (D s) x‖ₑ ^ 2
  let scale (D : ℝ → Torus2 → OneFormVal 𝔤) : ℝ≥0∞ :=
    ⨅ (t : ℝ) (_ : 0 < t ∧ ENNReal.ofReal (ε₀ * t⁻¹ * Real.log t⁻¹) ≤ 2 * deficit D t),
      ENNReal.ofReal t
  have hscale (D : ℝ → Torus2 → OneFormVal 𝔤) (hD : IsSmoothYMFlowFrom S A D) :
      scale D = scale B := by
    have heq (t : ℝ) : deficit D t = deficit B t := by
      have hflows := isYMFlowOn_Icc_unique S (isYMFlowOn_Icc_of_smooth S hD t)
        (isYMFlowOn_Icc_of_smooth S hB t) (hD.2.trans hB.2.symm)
      apply setLIntegral_congr_fun measurableSet_Icc
      intro s hs
      simp only [hflows s hs]
    simp only [scale, heq]
  change (⨅ (D : ℝ → Torus2 → OneFormVal 𝔤) (_ : IsSmoothYMFlowFrom S A D), scale D) = scale B
  apply le_antisymm
  · exact iInf_le_of_le B (iInf_le (fun _ : IsSmoothYMFlowFrom S A B => scale B) hB)
  · exact le_iInf fun D => le_iInf fun hD => (hscale D hD).ge

end YangMillsGlobal.Proofs

end
