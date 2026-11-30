/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryPacketVocabulary
public import YangMillsGlobal.Frozen.Section11.TauTailAtCandidate

import Mathlib.Tactic.NormNum
import YangMillsGlobal.Global.Admissibility
import YangMillsGlobal.Global.OrdinaryLifetimeAtThree

/-! # Provability check for the ordinary lifetime-tail candidate -/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V

/-- Internal (#100; C3 candidate check). The uniform tail applies on the smaller cap range. -/
theorem tauTailAt_internal_thm (S : YMHSetting n 𝔤 V) : tauTailAt_candidate S := by
  have hUniform := universalLifetimeAtSmallCap_internal_thm S
  unfold universalLifetimeAtSmallCap_internal at hUniform
  intro χ hχ
  filter_upwards [hUniform χ hχ] with C₀ hC₀
  refine Eventually.of_forall fun γ₀ => Eventually.of_forall fun a => ?_
  filter_upwards [hC₀] with ϰ hϰ
  obtain ⟨T₀, hT₀, c, hc, hTail⟩ := hϰ
  have hCeiling : (0 : ℝ) < 10 ^ (-10 : ℤ) := zpow_pos (by norm_num) _
  let ε := min T₀ (10 ^ (-10 : ℤ))
  have hε : 0 < ε := lt_min hT₀.1 hCeiling
  refine ⟨ε, ⟨hε, min_le_right _ _⟩, 1, by norm_num, c, hc, ?_⟩
  intro δ hδ ρ hρ Ω _mΩ P _hP 𝓕 _hRight W hW hNull σ hσ hFinite b hb T d Bext hPrep hMeas
  have hCap (x : Ω) : (T x : ℝ) ∈ Ioc 0 T₀ := by
    constructor
    · have hFlow := (hPrep x).2.2.1
      exact (mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 2)).mp hFlow.1.1
    · have hBound : (T x : ℝ) ≤ ε := by
        change (stateCap S ϰ a ε δ γ₀ (b x) : ℝ) ≤ ε
        rw [stateCap, capOf, Real.coe_toNNReal _ ENNReal.toReal_nonneg]
        exact AdmissibleRestart.restartHorizon_le_eps S δ (rOf ϰ) γ₀ (b x).val.2 hε.le _ _
      exact hBound.trans (min_le_left _ _)
  exact hTail ρ hρ a ε δ γ₀ hε hδ.1 P 𝓕 W hW hNull σ hσ hFinite b hb hCap d Bext hPrep hMeas

end YangMillsGlobal
