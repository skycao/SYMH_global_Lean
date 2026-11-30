/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffEnhancementDefs

import YangMillsGlobal.Stochastic.CutoffDerivativeEntries
import YangMillsGlobal.Stochastic.CutoffDerivativeLastContractionFour

/-! # Control of the cutoff derivative entries -/

public section

open ENNReal Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace TensorProduct Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

universe u

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ} {Ω : Type u} [MeasurableSpace Ω]

local notation "Conn" => OneFormVal 𝔤

/-- Internal (#106). Job 14 controls all six cutoff derivative entries. -/
theorem cutoffDerivativeEntries_control (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (_hχ : χ ∈ dyadicCutoffClass) :
    UniformBound S χ (fun I ϰ C =>
      ∀ i : Fin 3,
        Control I.P (fun ω m =>
          let d := (I.D ϰ ω m).derivative
          (![d.connBracket, d.higgsCurrentBracket, d.mixedCurrent] : Fin 3 → ℝ → Torus2 → Conn) i)
          (timeNorm I ϰ (-thetaOf ϰ)) 3 (rawScale I.T ϰ C 3) ∧
        Control I.P (fun ω m =>
          let d := (I.D ϰ ω m).derivative
          (![d.connHiggs, d.higgsCurrentHiggs, d.divConnMixed] : Fin 3 → ℝ → Torus2 → V) i)
          (timeNorm I ϰ (-thetaOf ϰ)) 3 (rawScale I.T ϰ C 3)) :=
  cutoffDerivativeEntries_control_of_contraction23 S _hχ
    (fun Q hQ hT => cutoffDerivativeContraction23_control S _hχ Q hQ hT)

end YangMillsGlobal.Proofs.CutoffEnhancement

end
