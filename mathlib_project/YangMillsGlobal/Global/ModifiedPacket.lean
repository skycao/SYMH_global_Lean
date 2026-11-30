/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.ModifiedContracts

import YangMillsGlobal.Global.ModifiedFirstFluctuations
import YangMillsGlobal.Global.ModifiedFirstMeanTwo
import YangMillsGlobal.Global.ModifiedForecastMomentsFour
import YangMillsGlobal.Global.ModifiedMainIteration
import YangMillsGlobal.Global.ModifiedNearYMExpectationFour
import YangMillsGlobal.Global.ModifiedRareErrors
import YangMillsGlobal.Global.ModifiedRareErrorsTwo
import YangMillsGlobal.Global.ModifiedSecondFluctuationsTwo
import YangMillsGlobal.Global.ModifiedStepPacket
import YangMillsGlobal.Global.ModifiedUniformMoments

/-! # The common packet for the modified iteration -/

public section

namespace YangMillsGlobal.Modified

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (#98; M). On the common parameter ranges, the step, forecast, drift
and uniform moment rows hold on one modified run. -/
theorem modifiedPacketGoal_of_rows (S : YMHSetting n 𝔤 V)
    (hI : nearYMExpectationGoal.{uLaw, _, _} S) (hK : mainIterationGoal.{uLaw, _, _} S)
    (hL : uniformIterationGoal.{uLaw, _, _} S) : modifiedPacketGoal.{uLaw, _, _} S := by
  have hStep := stepEstimates_forModifiedRuns_internal.{uLaw, _, _} S
  have hE := unrestrictedForecastGoal_internal_thm.{uLaw, _, _} S
  have hF := rareErrorsGoal_internal_thm.{uLaw, _, _} S
  have hG := firstMeanGoal_internal_thm.{uLaw, _, _} S
  have hH := firstFluctuationGoal_internal_thm.{uLaw, _, _} S
  have hJ := secondFluctuationGoal_internal_thm.{uLaw, _, _} S
  unfold unrestrictedForecastGoal at hE
  unfold rareErrorsGoal at hF
  unfold firstMeanGoal at hG
  unfold firstFluctuationGoal at hH
  unfold nearYMExpectationGoal at hI
  unfold secondFluctuationGoal at hJ
  unfold mainIterationGoal at hK
  unfold uniformIterationGoal at hL
  have hRows := rareErrors_forModifiedRuns_prod hStep
    (rareErrors_forModifiedRuns_prod hE (rareErrors_forModifiedRuns_prod hF
      (rareErrors_forModifiedRuns_prod hG (rareErrors_forModifiedRuns_prod hH
        (rareErrors_forModifiedRuns_prod hI (rareErrors_forModifiedRuns_prod hJ
          (rareErrors_forModifiedRuns_prod hK hL)))))))
  unfold modifiedPacketGoal
  refine withModifiedRun_of_forModifiedRuns_internal.{uLaw} S
    (conclusion := fun _ _ C₀ _ c _ _ (B : PacketBounds) L₀ _ {_ _ _ δ _ _} [_] _ D k R P W =>
      StepEstimatesAt D k R P W c C₀ B.toStepBounds ∧
      UnrestrictedAt D k R P W (B.unrestricted δ) ∧ RareErrorsAt D k R P W (B.rareErrors δ) ∧
      FirstMeanAt D k R P W ∧ FirstFluctuationAt D k R P W (B.firstFluctuation δ) ∧
      NearYMExpectationAt D k R P W B.decayCoefficient B.decayExponent (B.decayError δ) ∧
      SecondFluctuationAt D k R P W (B.secondFluctuation δ) ∧
      MainAt k R P L₀ (B.mainK δ) (B.mainMoments δ) ∧ UniformAt D k R P W L₀ (B.uniform δ))
    hRows (fun b => ?_) ?_
  · obtain ⟨step, unrestricted, rareErrors, _, firstFluctuation,
      ⟨decayCoefficient, decayExponent, decayError⟩, secondFluctuation, ⟨mainK, mainMoments⟩,
      uniform⟩ := b
    exact { toStepBounds := step
            unrestricted := unrestricted
            rareErrors := rareErrors
            firstFluctuation := firstFluctuation
            decayCoefficient := decayCoefficient
            decayExponent := decayExponent
            decayError := decayError
            secondFluctuation := secondFluctuation
            mainK := mainK
            mainMoments := mainMoments
            uniform := uniform }
  · intro χ ρ C₀ Krough C Krem b L₀ z ϰ a ε δ γ₀ Ω mΩ 𝓕 D k R P W h
    obtain ⟨step, unrestricted, rareErrors, _, firstFluctuation,
      ⟨decayCoefficient, decayExponent, decayError⟩, secondFluctuation, ⟨mainK, mainMoments⟩,
      uniform⟩ := b
    exact h

/-- Internal (#98; M). The step estimates, recursion and uniform moments hold on
one modified run. -/
theorem modifiedPacketGoal_internal_thm (S : YMHSetting n 𝔤 V) :
    modifiedPacketGoal.{uLaw, _, _} S :=
  modifiedPacketGoal_of_rows S (nearYMExpectationGoal_internal_thm S)
    (mainIterationGoal_internal_thm S) (uniformIterationGoal_internal_thm S)

end YangMillsGlobal.Modified
