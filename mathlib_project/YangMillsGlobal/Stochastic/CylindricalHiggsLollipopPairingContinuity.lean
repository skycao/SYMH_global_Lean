/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalHiggsCutoffLimitIdentification

import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Topology.Sequences
import YangMillsGlobal.Stochastic.CylindricalHiggsLollipopRows
import YangMillsGlobal.Stochastic.CylindricalLollipopPairingContinuity
import YangMillsGlobal.Stochastic.LinearObjectNegHolderSummation
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel

/-! # The physical Higgs limit on outgoing positive-lag boxes -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {w : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}

/-- The same physical Higgs cutoff limit vanishes at the initial endpoint
and has jointly continuous outgoing pairings on every positive-start box.
The tested rows are the original uncut Wiener integrals, including zero
at the empty initial window. -/
theorem IsInitialClassFlow.exists_higgsCutoffLimit_with_continuousOutgoingPairing
    {S : YMHSetting n 𝔤 V} {κ T H : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hT₀ : 0 < T) (hT : T ≤ 1) (hH : 0 ≤ H)
    {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hK : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (T + H) B K)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχ : χ ∈ dyadicCutoffClass)
    (hW : IsCylindricalWiener 𝓕 P w) :
    let I := Icc (0 : ℝ) T
    let Q := I × Torus2
    ∃ (U : ℕ → Q × Ω → V) (u : Ω → ℝ → TestDual V)
      (hUc : ∀ k ω, Continuous fun p => U k (p, ω)),
      (∀ k, Measurable (U k)) ∧
      (∀ k (p : Q), 0 < (p.1 : ℝ) → ∀ᵐ ω ∂P, Tendsto
        (fun r => noisePathIntegral (fun s => noiseHiggs (w ω s))
          (fun s y => rhoEps ρ ((1 / 2 : ℝ) ^ k) ((p.1 : ℝ) - s) • K s y p.1 p.2) r p.1)
        (𝓝[>] (0 : ℝ)) (𝓝 (U k (p, ω)))) ∧
      (∀ᵐ ω ∂P,
        u ω 0 = 0 ∧
        IsContNegHolderOn (-κ) I (u ω) ∧
        TendstoNegHolderUniformlyOn (-κ) I
          (fun k t => if ht : t ∈ I then torusContinuousTestDual
            ⟨fun x => U k ((⟨t, ht⟩, x), ω),
              (hUc k ω).comp (continuous_const.prodMk continuous_id)⟩ else 0) (u ω) atTop ∧
        ∀ {a R : ℝ}, 0 < a → a ≤ T → 0 < R → 2 * R ≤ H →
          Continuous (fun p : (Icc a T × Icc R (2 * R)) × Torus2 =>
            pairKernel (u ω (p.1.1 : ℝ))
              (fun y => K (p.1.1 : ℝ) y ((p.1.1 : ℝ) + (p.1.2 : ℝ)) p.2))) ∧
      ∀ b ∈ I, ∀ (φ : testFunctions) (v : V), ∃ J : cylindricalIntervalClosure V,
        (J : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          covariantSpatialTestedRow K b ⇑(testComponentEmbedding v φ) ∧
        (fun ω => inner ℝ v (u ω b φ)) =ᵐ[P] (hW.noiseHiggs.cylindricalIntegration J : Ω → ℝ) := by
  classical
  intro I Q
  have hK₀ : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B K :=
    IsFundamentalSolOn.mono_horizon (le_add_of_nonneg_right hH) hK
  obtain ⟨U, _, u, hUc, hUm, _, hPath, _, hLimit, hTests⟩ :=
    hI.exists_continuousHiggsCutoffLimit_with_uncutTestedResponse hκ hκ₁ hT₀ hT hK₀ hρ hχ hW
  have hZero : ∀ᵐ ω ∂P, u ω 0 = 0 := by
    filter_upwards [hLimit] with ω hω
    let : CompleteSpace V := FiniteDimensional.complete ℝ V
    have h0 : 0 ∈ I := ⟨le_rfl, hT₀.le⟩
    let G (k : ℕ) (t : ℝ) : TestDual V :=
      if ht : t ∈ I then torusContinuousTestDual
        ⟨fun x => U k ((⟨t, ht⟩, x), ω),
          (hUc k ω).comp (continuous_const.prodMk continuous_id)⟩ else 0
    have hGzero (k : ℕ) (x : Torus2) :
        U k (((⟨0, h0⟩ : I), x), ω) = 0 := hω.1 k (⟨0, h0⟩, x) rfl
    apply LinearMap.ext
    intro φ
    change u ω 0 φ = 0
    have heval (k : ℕ) : G k 0 φ = 0 := by
      dsimp only [G]
      rw [dite_eq_left h0]
      change (∫ x : Torus2, (φ : Torus2 → ℝ) x • U k ((⟨0, h0⟩, x), ω)) = 0
      simp only [hGzero, smul_zero, integral_zero]
    have hlim := tendsto_apply_of_negHolderUniformLimit (F := G)
      hκ (hκ₁.le.trans (by norm_num)) h0 hω.2.2.2.2 φ
    exact tendsto_nhds_unique hlim (by simpa only [heval] using tendsto_const_nhds)
  refine ⟨U, u, hUc, hUm, hPath, ?_, ?_⟩
  · filter_upwards [hZero, hLimit] with ω hω₀ hω
    refine ⟨hω₀, hω.2.2.2.1, hω.2.2.2.2, ?_⟩
    intro a R ha haT hR h2R
    exact continuous_pairKernel_lollipopOutgoing_of_smooth hκ hκ₁ ha haT hR h2R hK.1 hω.2.2.2.1
  · intro b hb φ v
    rcases eq_or_lt_of_le hb.1 with h | h
    · subst b
      refine ⟨0, ?_, ?_⟩
      · have hRow : covariantSpatialTestedRow K 0 ⇑(testComponentEmbedding v φ) = 0 := by
          funext z
          simp [covariantSpatialTestedRow]
        rw [hRow, Submodule.coe_zero]
        exact Lp.coeFn_zero V 2 volume
      · rw [map_zero]
        filter_upwards [hZero, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P)] with ω hω hz
        rw [hω, LinearMap.zero_apply, inner_zero_right]
        exact hz.symm
    · exact hTests (⟨b, h.le⟩ : ℝ≥0) (NNReal.coe_pos.1 h) hb.2 φ v

omit [IsProbabilityMeasure P] in
private theorem exists_measurable_continuous_version_of_ae_continuous
    {D E : Type*} [MetricSpace D] [SecondCountableTopology D] [Nonempty D]
    [MeasurableSpace D] [BorelSpace D] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {f : D → Ω → E} (hCont : ∀ᵐ ω ∂P, Continuous fun p => f p ω)
    (hPoint : ∀ p, AEStronglyMeasurable (f p) P) :
    ∃ Z : D × Ω → E, Measurable Z ∧ (∀ ω, Continuous fun p => Z (p, ω)) ∧
      ∀ᵐ ω ∂P, ∀ p, Z (p, ω) = f p ω := by
  classical
  let d : ℕ → D := TopologicalSpace.denseSeq D
  let g (k : ℕ) : Ω → E := (hPoint (d k)).mk (f (d k))
  have hg (k : ℕ) : f (d k) =ᵐ[P] g k := (hPoint (d k)).ae_eq_mk
  have hAE : ∀ᵐ ω ∂P, (Continuous fun p => f p ω) ∧ ∀ k, f (d k) ω = g k ω :=
    hCont.and (ae_all_iff.2 hg)
  obtain ⟨N, hSN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hAE)
  have hGood (ω : Ω) (hω : ω ∉ N) :
      (Continuous fun p => f p ω) ∧ ∀ k, f (d k) ω = g k ω := by
    by_contra h
    exact hω (hSN h)
  let Z (p : D) (ω : Ω) := if ω ∈ N then 0 else f p ω
  have hZc (ω : Ω) : Continuous fun p => Z p ω := by
    by_cases hω : ω ∈ N
    · simpa only [Z, ite_eq_left hω] using (continuous_const (y := (0 : E)))
    · simpa only [Z, ite_eq_right hω] using (hGood ω hω).1
  have hZd (k : ℕ) : Measurable (Z (d k)) := by
    have hEq : Z (d k) = fun ω => if ω ∈ N then 0 else g k ω := by
      funext ω
      by_cases hω : ω ∈ N
      · simp only [Z, ite_eq_left hω]
      · simpa only [Z, ite_eq_right hω] using (hGood ω hω).2 k
    rw [hEq]
    exact Measurable.ite hNm measurable_const (hPoint (d k)).measurable_mk
  have hZm (p : D) : Measurable (Z p) := by
    have hDense : DenseRange d := TopologicalSpace.denseRange_denseSeq D
    obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.1 (hDense p)
    choose j hj using hx
    apply measurable_of_tendsto_metrizable (f := fun k => Z (x k))
    · intro k
      rw [← hj k]
      exact hZd (j k)
    · exact tendsto_pi_nhds.2 fun ω => ((hZc ω).tendsto p).comp hlim
  refine ⟨Function.uncurry Z, measurable_uncurry_of_continuous_of_measurable hZc hZm, hZc, ?_⟩
  have hNae : ∀ᵐ ω ∂P, ω ∉ N := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hN0
  exact hNae.mono fun ω hω p => by simp only [Function.uncurry_apply_pair, Z, ite_eq_right hω]

/-- On each compact positive-start box, a jointly measurable continuous
version agrees with the actual outgoing Higgs pairing on one event. -/
theorem exists_measurable_higgsLollipop_pairing_on_box
    {S : YMHSetting n 𝔤 V} {κ T H a R : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hκ : 0 < κ) (hκ₁ : κ < 1) (ha : 0 < a) (haT : a ≤ T)
    (hR : 0 < R) (h2R : 2 * R ≤ H)
    (hB : IsYMFlowOn S (Ioc 0 (T + H)) B)
    {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hK : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (T + H) B K)
    (hW : IsCylindricalWiener 𝓕 P w) {u : Ω → ℝ → TestDual V}
    (hCont : ∀ᵐ ω ∂P, IsContNegHolderOn (-κ) (Icc 0 T) (u ω))
    (hTests : ∀ b ∈ Icc 0 T, ∀ (φ : testFunctions) (v : V),
      ∃ J : cylindricalIntervalClosure V,
        (J : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          covariantSpatialTestedRow K b ⇑(testComponentEmbedding v φ) ∧
        (fun ω => inner ℝ v (u ω b φ)) =ᵐ[P]
          (hW.noiseHiggs.cylindricalIntegration J : Ω → ℝ)) :
    let Q := (Icc a T × Icc R (2 * R)) × Torus2
    ∃ Z : Q × Ω → V, Measurable Z ∧ (∀ ω, Continuous fun p => Z (p, ω)) ∧
      ∀ᵐ ω ∂P, ∀ p : Q, Z (p, ω) = pairKernel (u ω (p.1.1 : ℝ))
        (fun y => K (p.1.1 : ℝ) y ((p.1.1 : ℝ) + (p.1.2 : ℝ)) p.2) := by
  intro Q
  let f (p : Q) (ω : Ω) := pairKernel (u ω (p.1.1 : ℝ))
    (fun y => K (p.1.1 : ℝ) y ((p.1.1 : ℝ) + (p.1.2 : ℝ)) p.2)
  let : Nonempty Q := ⟨((⟨a, le_rfl, haT⟩, ⟨R, le_rfl, by linarith⟩), 0)⟩
  apply exists_measurable_continuous_version_of_ae_continuous (f := f)
  · exact hCont.mono fun ω hω =>
      continuous_pairKernel_lollipopOutgoing_of_smooth hκ hκ₁ ha haT hR h2R hK.1 hω
  · intro p
    let t := (p.1.1 : ℝ)
    let s := (p.1.2 : ℝ)
    have ht : 0 < t := ha.trans_le p.1.1.property.1
    have hts : t < t + s := lt_add_of_pos_right _ (hR.trans_le p.1.2.property.1)
    have hs : t + s ≤ T + H := add_le_add p.1.1.property.2 (p.1.2.property.2.trans h2R)
    obtain ⟨F, _, hF⟩ := exists_higgsLollipop_outgoing_sameWiener S hB hK ht hts hs p.2 hW
      (hTests t ⟨ht.le, p.1.1.property.2⟩)
    exact (hW.noiseHiggs.stronglyMeasurable_cylindricalVectorIntegral F).aestronglyMeasurable.congr
      hF.symm

end YangMillsGlobal

end
