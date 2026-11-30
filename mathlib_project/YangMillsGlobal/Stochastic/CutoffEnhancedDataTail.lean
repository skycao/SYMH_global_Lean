/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffEnhancementDefs
public import YangMillsGlobal.Frozen.Section8.EnhancedDataDistance
import YangMillsGlobal.Stochastic.CutoffEnhancedDataTailAbstract
import YangMillsGlobal.Stochastic.CutoffLinearModSolNorm
import YangMillsGlobal.Stochastic.CutoffPowerTwo
import YangMillsGlobal.Stochastic.CutoffPowerThreeTwo
import YangMillsGlobal.Stochastic.CutoffParacontrolledTensorThree

/-! Internal (#106; simultaneous cutoff-supremum tail and enhanced-data Cauchy limit). -/

public section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

universe u
variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ} {Ω : Type u} [MeasurableSpace Ω]

local notation "Conn" => OneFormVal 𝔤

private def tailConnDerivative (D : EnhancedData 𝔤 V) : Fin 3 → ℝ → Torus2 → Conn :=
  let d := D.derivative
  ![d.connBracket, d.higgsCurrentBracket, d.mixedCurrent]

private def tailHiggsDerivative (D : EnhancedData 𝔤 V) : Fin 3 → ℝ → Torus2 → V :=
  let d := D.derivative
  ![d.connHiggs, d.higgsCurrentHiggs, d.divConnMixed]

private noncomputable def tailDerivativeNorm (I : Inputs S χ Ω) (ϰ : ℝ)
    (D : EnhancedData 𝔤 V) : Fin 3 ⊕ Fin 3 → ℝ≥0∞ :=
  Sum.elim (fun i => timeNorm I ϰ (-thetaOf ϰ) (tailConnDerivative D i))
    (fun i => timeNorm I ϰ (-thetaOf ϰ) (tailHiggsDerivative D i))

private noncomputable def tailParaNorm (I : Inputs S χ Ω) (ϰ : ℝ)
    (D : EnhancedData 𝔤 V) (ij : Fin 2 × Fin 2) : ℝ≥0∞ :=
  timeNorm I ϰ (-thetaOf ϰ) (D.paracontrolled ij.1 ij.2)

private def tailDegree : Fin 8 → ℕ := ![1, 2, 2, 2, 3, 2, 2, 3]

private noncomputable def tailComponents (I : Inputs S χ Ω) (ϰ : ℝ)
    (D : EnhancedData 𝔤 V) : Fin 8 → ℝ≥0∞ :=
  let κ := kappaOf ϰ
  let A := oneFormAct S.bracket
  let H := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  ![modSolNorm (yAct S) I.B ϰ I.T (-κ) D.ansatz.linear,
    solNorm A I.B I.T (1 - 2 * κ) 0 D.ansatz.quadraticConn,
    solNorm A I.B I.T (1 - 2 * κ) 0 D.ansatz.quadraticHiggsCurrent,
    solNorm H I.B I.T (1 - 2 * κ) 0 D.ansatz.quadraticMixed,
    ∑ i, tailDerivativeNorm I ϰ D i,
    ∑ i, tailParaNorm I ϰ D i,
    timeNorm I ϰ (-κ) D.powerTwo,
    timeNorm I ϰ (-3 * κ / 2) D.powerThree]

private theorem enhancedDataSize_eq_sum_tailComponents (I : Inputs S χ Ω) (ϰ : ℝ)
    (D : EnhancedData 𝔤 V) :
    enhancedDataSize S I.B ϰ I.T D =
      ∑ i, tailComponents I ϰ D i ^ (tailDegree i : ℝ)⁻¹ := by
  simp only [enhancedDataSize, tailComponents, tailDegree, tailDerivativeNorm, tailParaNorm,
    tailConnDerivative, tailHiggsDerivative, timeNorm, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Nat.cast_one, Nat.cast_ofNat, inv_one,
    ENNReal.rpow_one, add_zero, add_assoc, one_div]

-- The field-wise difference inside the frozen distance.
private def tailDataDifference (D D' : EnhancedData 𝔤 V) : EnhancedData 𝔤 V where
  ansatz :=
    { linearConn := D.ansatz.linearConn - D'.ansatz.linearConn
      linearHiggs := D.ansatz.linearHiggs - D'.ansatz.linearHiggs
      quadraticConn := D.ansatz.quadraticConn - D'.ansatz.quadraticConn
      quadraticHiggsCurrent := D.ansatz.quadraticHiggsCurrent - D'.ansatz.quadraticHiggsCurrent
      quadraticMixed := D.ansatz.quadraticMixed - D'.ansatz.quadraticMixed }
  derivative :=
    { connBracket := D.derivative.connBracket - D'.derivative.connBracket
      higgsCurrentBracket := D.derivative.higgsCurrentBracket - D'.derivative.higgsCurrentBracket
      mixedCurrent := D.derivative.mixedCurrent - D'.derivative.mixedCurrent
      connHiggs := D.derivative.connHiggs - D'.derivative.connHiggs
      higgsCurrentHiggs := D.derivative.higgsCurrentHiggs - D'.derivative.higgsCurrentHiggs
      divConnMixed := D.derivative.divConnMixed - D'.derivative.divConnMixed }
  paracontrolled := D.paracontrolled - D'.paracontrolled
  powerTwo := D.powerTwo - D'.powerTwo
  powerThree := D.powerThree - D'.powerThree

private theorem enhancedDataDistance_eq_sum_tailComponents (I : Inputs S χ Ω) (ϰ : ℝ)
    (D D' : EnhancedData 𝔤 V) :
    enhancedDataDistance S I.B ϰ I.T D D' =
      ∑ i, tailComponents I ϰ (tailDataDifference D D') i ^ (tailDegree i : ℝ)⁻¹ :=
  enhancedDataSize_eq_sum_tailComponents I ϰ (tailDataDifference D D')

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem tailDataDifference_linear (D D' : EnhancedData 𝔤 V) :
    (tailDataDifference D D').ansatz.linear = D.ansatz.linear - D'.ansatz.linear := by
  funext j t x
  simp only [tailDataDifference, EnhancedAnsatz.linear, Pi.sub_apply, map_sub]
  abel

private def TailControl (P : Measure Ω) (X : Ω → ℕ → ℝ≥0∞)
    (D : Ω → ℕ × ℕ → ℝ≥0∞) (d : ℕ) (M : ℝ) : Prop :=
  Moment P (fun ω => ⨆ m, X ω m) d M ∧
    (∀ m, AEMeasurable (fun ω => X ω m) P) ∧
    ∀ᵐ ω ∂P, Tendsto (D ω) atTop (𝓝 0)

private theorem tailControl_sum {ι : Type*} [Fintype ι] {P : Measure Ω}
    {X : ι → Ω → ℕ → ℝ≥0∞} {D : ι → Ω → ℕ × ℕ → ℝ≥0∞}
    {T ϰ : ℝ} {d : ℕ} {C : ι → ℝ} (hT : 0 ≤ T) (hC : ∀ i, 0 ≤ C i)
    (h : ∀ i, TailControl P (X i) (D i) d (rawScale T ϰ (C i) d)) :
    TailControl P (fun ω m => ∑ i, X i ω m) (fun ω mm => ∑ i, D i ω mm)
      d (rawScale T ϰ (∑ i, C i) d) := by
  refine ⟨?_, fun m => Finset.univ.aemeasurable_fun_sum fun i _ => (h i).2.1 m, ?_⟩
  · have hScale (i : ι) : 0 ≤ rawScale T ϰ (C i) d :=
      mul_nonneg (hC i) (Real.rpow_nonneg hT _)
    simpa only [rawScale, Finset.sum_mul] using
      moment_cutoffSup_finset_sum Finset.univ X d (fun i => rawScale T ϰ (C i) d)
        (fun i _ => hScale i) (fun i _ => (h i).2.1) (fun i _ => (h i).1)
  · filter_upwards [ae_all_iff.2 (fun i => (h i).2.2)] with ω hω
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hω i)

/-- Internal (#106; simultaneous size tail and distance limit given Jobs 9 and 14). -/
theorem cutoffEnhancedData_size_tail_and_cauchy_of_components
    (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (hQuadratic : UniformBound.{u, _, _} S χ (fun I ϰ C =>
      let α := 1 - 2 * kappaOf ϰ
      let M := rawScale I.T ϰ C 2
      Control I.P (fun ω m => (I.D ϰ ω m).ansatz.quadraticConn)
        (solNorm (oneFormAct S.bracket) I.B I.T α 0) 2 M ∧
      Control I.P (fun ω m => (I.D ϰ ω m).ansatz.quadraticHiggsCurrent)
        (solNorm (oneFormAct S.bracket) I.B I.T α 0) 2 M ∧
      Control I.P (fun ω m => (I.D ϰ ω m).ansatz.quadraticMixed)
        (solNorm ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) I.B I.T α 0) 2 M))
    (hDerivative : UniformBound.{u, _, _} S χ (fun I ϰ C =>
      ∀ i : Fin 3,
        Control I.P (fun ω m =>
          let d := (I.D ϰ ω m).derivative
          (![d.connBracket, d.higgsCurrentBracket, d.mixedCurrent] : Fin 3 → ℝ → Torus2 → Conn) i)
          (timeNorm I ϰ (-thetaOf ϰ)) 3 (rawScale I.T ϰ C 3) ∧
        Control I.P (fun ω m =>
          let d := (I.D ϰ ω m).derivative
          (![d.connHiggs, d.higgsCurrentHiggs, d.divConnMixed] : Fin 3 → ℝ → Torus2 → V) i)
          (timeNorm I ϰ (-thetaOf ϰ)) 3 (rawScale I.T ϰ C 3))) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128), ∃ c > (0 : ℝ),
        ∀ {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω),
          I.Admissible C₀ ϰ T₀ →
          let U := fun ω => ⨆ m, enhancedDataSize S I.B ϰ I.T (I.D ϰ ω m)
          AEMeasurable U I.P ∧
          (∀ R ≥ (1 : ℝ),
            I.P {ω | ENNReal.ofReal (I.T ^ (-lambda1Of ϰ / 2) * R) ≤ U ω} ≤
              ENNReal.ofReal (c⁻¹ * Real.exp (-c * R ^ 2))) ∧
          (∀ᵐ ω ∂I.P, Tendsto (fun mm : ℕ × ℕ =>
            enhancedDataDistance S I.B ϰ I.T (I.D ϰ ω mm.1) (I.D ϰ ω mm.2)) atTop (𝓝 0)) := by
  have hLinear := cutoffLinearModSolNorm_control S hχ
  have hTwo := cutoffPowerTwo_control S hχ
  have hThree := cutoffPowerThree_control S hχ
  have hPara := cutoffParacontrolled_control S hχ
  unfold UniformBound at hLinear hQuadratic hDerivative hPara hTwo hThree
  filter_upwards [hLinear, hQuadratic, hDerivative, hPara, hTwo, hThree]
    with C₀ hLinear hQuadratic hDerivative hPara hTwo hThree
  filter_upwards [hLinear, hQuadratic, hDerivative, hPara, hTwo, hThree]
    with ϰ hLinear hQuadratic hDerivative hPara hTwo hThree
  obtain ⟨TL, hTL, CL, hCL, hLinear⟩ := hLinear
  obtain ⟨TQ, hTQ, CQ, hCQ, hQuadratic⟩ := hQuadratic
  obtain ⟨TD, hTD, CD, hCD, hDerivative⟩ := hDerivative
  obtain ⟨TP, hTP, CP, hCP, hPara⟩ := hPara
  obtain ⟨T₂, hT₂, C₂, hC₂, hTwo⟩ := hTwo
  obtain ⟨T₃, hT₃, C₃, hC₃, hThree⟩ := hThree
  let T₀ := min TL (min TQ (min TD (min TP (min T₂ T₃))))
  have hT₀ : T₀ ∈ Ioc (0 : ℝ) (1 / 128) :=
    ⟨lt_min hTL.1 (lt_min hTQ.1 (lt_min hTD.1 (lt_min hTP.1 (lt_min hT₂.1 hT₃.1)))),
      (min_le_left _ _).trans hTL.2⟩
  let C : Fin 8 → ℝ :=
    ![CL, CQ, CQ, CQ, ∑ _ : Fin 3 ⊕ Fin 3, CD, ∑ _ : Fin 2 × Fin 2, CP, C₂, C₃]
  have hd (i : Fin 8) : 0 < tailDegree i := by fin_cases i <;> decide
  have hC (i : Fin 8) : 0 ≤ C i := by
    fin_cases i
    · exact hCL.le
    · exact hCQ.le
    · exact hCQ.le
    · exact hCQ.le
    · change 0 ≤ ∑ _ : Fin 3 ⊕ Fin 3, CD
      exact Finset.sum_nonneg fun _ _ => hCD.le
    · change 0 ≤ ∑ _ : Fin 2 × Fin 2, CP
      exact Finset.sum_nonneg fun _ _ => hCP.le
    · exact hC₂.le
    · exact hC₃.le
  obtain ⟨c, hc, htail⟩ := cutoffSup_sum_roots_tail_and_cauchy Finset.univ tailDegree C
    (fun i _ => hd i) (fun i _ => hC i)
  refine ⟨T₀, hT₀, c, hc, ?_⟩
  intro Ω _ I hI
  let _ : IsProbabilityMeasure I.P := hI.1
  have hTimes : I.T ≤ TL ∧ I.T ≤ TQ ∧ I.T ≤ TD ∧ I.T ≤ TP ∧ I.T ≤ T₂ ∧ I.T ≤ T₃ := by
    simpa only [T₀, le_min_iff] using hI.2.2.1.2
  have atHorizon {T : ℝ} (hT : I.T ≤ T) : I.Admissible C₀ ϰ T :=
    ⟨hI.1, hI.2.1, ⟨hI.2.2.1.1, hT⟩, hI.2.2.2⟩
  have hL := hLinear I (atHorizon hTimes.1)
  have hQ := hQuadratic I (atHorizon hTimes.2.1)
  have hD := hDerivative I (atHorizon hTimes.2.2.1)
  have hP := hPara I (atHorizon hTimes.2.2.2.1)
  have h₂ := hTwo I (atHorizon hTimes.2.2.2.2.1)
  have h₃ := hThree I (atHorizon hTimes.2.2.2.2.2)
  let X (i : Fin 8) (ω : Ω) (m : ℕ) := tailComponents I ϰ (I.D ϰ ω m) i
  let D (i : Fin 8) (ω : Ω) (mm : ℕ × ℕ) :=
    tailComponents I ϰ (tailDataDifference (I.D ϰ ω mm.1) (I.D ϰ ω mm.2)) i
  have hParts (i : Fin 8) :
      TailControl I.P (X i) (D i) (tailDegree i) (rawScale I.T ϰ (C i) (tailDegree i)) := by
    fin_cases i
    · refine ⟨hL.1, hL.2.1, ?_⟩
      change ∀ᵐ ω ∂I.P, Tendsto (fun mm : ℕ × ℕ =>
        modSolNorm (yAct S) I.B ϰ I.T (-kappaOf ϰ)
          (tailDataDifference (I.D ϰ ω mm.1) (I.D ϰ ω mm.2)).ansatz.linear) atTop (𝓝 0)
      simpa only [tailDataDifference_linear] using hL.2.2
    · exact hQ.1
    · exact hQ.2.1
    · exact hQ.2.2
    · change TailControl I.P (fun ω m => ∑ j, tailDerivativeNorm I ϰ (I.D ϰ ω m) j)
        (fun ω mm => ∑ j, tailDerivativeNorm I ϰ
          (tailDataDifference (I.D ϰ ω mm.1) (I.D ϰ ω mm.2)) j)
        3 (rawScale I.T ϰ (∑ _ : Fin 3 ⊕ Fin 3, CD) 3)
      refine tailControl_sum hI.2.2.1.1.le (fun _ => hCD.le) ?_
      intro j
      cases j with
      | inl j =>
        refine ⟨(hD j).1.1, (hD j).1.2.1, ?_⟩
        have hsub (U U' : EnhancedData 𝔤 V) :
            tailConnDerivative (tailDataDifference U U') j =
              tailConnDerivative U j - tailConnDerivative U' j := by
          fin_cases j <;> rfl
        simp only [tailDerivativeNorm, Sum.elim_inl, hsub]
        exact (hD j).1.2.2
      | inr j =>
        refine ⟨(hD j).2.1, (hD j).2.2.1, ?_⟩
        have hsub (U U' : EnhancedData 𝔤 V) :
            tailHiggsDerivative (tailDataDifference U U') j =
              tailHiggsDerivative U j - tailHiggsDerivative U' j := by
          fin_cases j <;> rfl
        simp only [tailDerivativeNorm, Sum.elim_inr, hsub]
        exact (hD j).2.2.2
    · change TailControl I.P (fun ω m => ∑ j, tailParaNorm I ϰ (I.D ϰ ω m) j)
        (fun ω mm => ∑ j, tailParaNorm I ϰ
          (tailDataDifference (I.D ϰ ω mm.1) (I.D ϰ ω mm.2)) j)
        2 (rawScale I.T ϰ (∑ _ : Fin 2 × Fin 2, CP) 2)
      exact tailControl_sum hI.2.2.1.1.le (fun _ => hCP.le) fun j => hP j.1 j.2
    · exact h₂
    · exact h₃
  have h := htail I.P hI.2.2.1.1 ϰ X D
    (fun i _ => (hParts i).2.1) (fun i _ => (hParts i).1) (fun i _ => (hParts i).2.2)
  simpa only [X, D, enhancedDataSize_eq_sum_tailComponents,
    enhancedDataDistance_eq_sum_tailComponents] using h

end YangMillsGlobal.Proofs.CutoffEnhancement
end
