/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.TestedFieldIdentification
public import YangMillsGlobal.Stochastic.CylindricalLagBandCutoffConvergence
public import YangMillsGlobal.Stochastic.CylindricalKernelLollipopBase
public import YangMillsGlobal.Frozen.Analysis.IsContNegHolderOn
public import YangMillsGlobal.Frozen.Analysis.TendstoNegHolderUniformlyOn
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass

import YangMillsGlobal.Heat.RoughPropagation

/-! # Identify the actual dyadic cutoff limit with the tested response -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
  {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}

/-- A single continuous physical cutoff limit represents the uncut tested response
at each fixed positive terminal time. The row and component identities retain the
actual Wiener operator needed by outgoing propagation. -/
theorem IsInitialClassFlow.exists_continuousCutoffLimit_with_uncutTestedResponse
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hT₀ : 0 < T) (hT : T ≤ 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχ : χ ∈ dyadicCutoffClass)
    (hW : IsCylindricalWiener 𝓕 P W) :
    let I := Icc (0 : ℝ) T
    let Q := I × Torus2
    ∃ (U : ℕ → Q × Ω → OneFormVal 𝔤) (u : Ω → ℝ → TestDual (OneFormVal 𝔤))
      (hUc : ∀ k ω, Continuous fun p => U k (p, ω)),
      (∀ k, Measurable (U k)) ∧
      (∀ k (p : Q), 0 < (p.1 : ℝ) → ∀ᵐ ω ∂P, Tendsto
        (fun r => noisePathIntegral (W ω)
          (fun s y => rhoEps ρ ((1 / 2 : ℝ) ^ k) ((p.1 : ℝ) - s) • q s y p.1 p.2) r p.1)
        (𝓝[>] (0 : ℝ)) (𝓝 (U k (p, ω)))) ∧
      (∀ᵐ ω ∂P,
        (∀ k (p : Q), (p.1 : ℝ) = 0 → U k (p, ω) = 0) ∧
        IsContNegHolderOn (-κ) I (u ω) ∧
        TendstoNegHolderUniformlyOn (-κ) I
          (fun k t => if ht : t ∈ I then torusContinuousTestDual
            ⟨fun x => U k ((⟨t, ht⟩, x), ω),
              (hUc k ω).comp (continuous_const.prodMk continuous_id)⟩ else 0) (u ω) atTop) ∧
      ∀ b : ℝ≥0, 0 < b → (b : ℝ) ≤ T →
      ∃ (Λ : ℝ → C(Torus2, OneFormVal 𝔤) →L[ℝ] Lp ℝ 2 P)
      (Λ₀ : C(Torus2, OneFormVal 𝔤) →L[ℝ] Lp ℝ 2 P) (C : ℝ)
      (Z : Ω → TestDual (OneFormVal 𝔤)),
      0 ≤ C ∧
      (∀ ε, 0 < ε → ∀ φ : C(Torus2, OneFormVal 𝔤),
        ∃ g : cylindricalIntervalClosure (OneFormVal 𝔤),
          (g : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            cylindricalTimeWindow b (fun z => rhoEps ρ ε ((b : ℝ) - z.1) •
              ∫ x : Torus2, (q z.1 z.2 b x).adjoint (φ x)) ∧
          Λ ε φ = hW.cylindricalIntegration g) ∧
      (∀ φ : C(Torus2, OneFormVal 𝔤),
        ∀ hrow : MemLp (spatialTestedRow q b ⇑φ) 2 (volume : Measure (ℝ × Torus2)),
        ∃ j : cylindricalIntervalClosure (OneFormVal 𝔤),
          (j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) = hrow.toLp _ ∧
          Λ₀ φ = hW.cylindricalIntegration j) ∧
      (∀ ε, ε ≤ 0 → Λ ε = Λ₀) ∧
      (∀ ε, 0 < ε → ‖Λ ε - Λ₀‖ ≤ C * ε) ∧
      (∀ ω, IsDistribution (Z ω)) ∧
      (∀ φ : testFunctions, ∀ i : Fin (Module.finrank ℝ (OneFormVal 𝔤)),
        (fun ω => inner ℝ (stdOrthonormalBasis ℝ (OneFormVal 𝔤) i) (u ω b φ)) =ᵐ[P]
          (Λ₀ (testComponentEmbedding
            (stdOrthonormalBasis ℝ (OneFormVal 𝔤) i) φ) : Ω → ℝ)) ∧
      ∀ᵐ ω ∂P, u ω b = Z ω ∧ Z ω ∈ negHolderSpace (-κ) := by
  classical
  obtain ⟨U, u, hUc, hUm, hPath, hLimit⟩ :=
    hI.exists_ae_dyadicCutoffCurvatureResponse_negHolderUniformLimit hκ hκ₁
      hT₀ hT hq hρ hχ hW
  refine ⟨U, u, hUc, hUm, hPath, hLimit.mono (fun _ hω => ⟨hω.1, hω.2.2⟩), ?_⟩
  intro b hb hbT
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hUniform : ∀ᵐ ω ∂P,
      TendstoNegHolderUniformlyOn (-κ) (Icc (0 : ℝ) T)
      (fun k t => if ht : t ∈ Icc (0 : ℝ) T then torusContinuousTestDual
        ⟨fun x => U k ((⟨t, ht⟩, x), ω),
          (hUc k ω).comp (continuous_const.prodMk continuous_id)⟩ else 0)
      (u ω) atTop := hLimit.mono fun ω hω => hω.2.2.2
  obtain ⟨Λ, Λ₀, C, Z, hC, hΛ, hΛ₀, hΛneg, hRate, hZdist, _hZmeas,
    _hZSynthesis, hZcomponent, hZvector⟩ :=
      hI.exists_random_testDual_testedCurvatureResponse hκ₁ hb hbT hq hρ hW
  let I : Set ℝ := Icc (0 : ℝ) T
  have hbI : (b : ℝ) ∈ I := ⟨le_of_lt hbpos, hbT⟩
  let V (k : ℕ) (ω : Ω) : C(Torus2, OneFormVal 𝔤) :=
    ⟨fun x => U k ((⟨(b : ℝ), hbI⟩, x), ω),
      (hUc k ω).comp (continuous_const.prodMk continuous_id)⟩
  have hVmeas (k : ℕ) : Measurable fun p : Torus2 × Ω => V k p.2 p.1 := by
    change Measurable fun p : Torus2 × Ω => U k (((⟨(b : ℝ), hbI⟩, p.1), p.2))
    exact (hUm k).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hVpath (k : ℕ) (x : Torus2) : ∀ᵐ ω ∂P, Tendsto
      (fun r => noisePathIntegral (W ω)
        (fun s y => rhoEps ρ ((1 / 2 : ℝ) ^ k) ((b : ℝ) - s) •
          q s y (b : ℝ) x) r (b : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 (V k ω x)) := by
    let p : ↑I × Torus2 := (⟨(b : ℝ), hbI⟩, x)
    have hp := hPath k p hbpos
    simpa only [p, V, ContinuousMap.coe_mk] using hp
  let F (k : ℕ) (ω : Ω) (t : ℝ) : TestDual (OneFormVal 𝔤) :=
    if ht : t ∈ I then
      torusContinuousTestDual
        ⟨fun x => U k ((⟨t, ht⟩, x), ω),
          (hUc k ω).comp (continuous_const.prodMk continuous_id)⟩
    else 0
  have hF : ∀ᵐ ω ∂P, ∀ k, F k ω (b : ℝ) ∈ negHolderSpace (-κ) := by
    filter_upwards [] with ω k
    simp only [F, dite_eq_left hbI]
    exact torusContinuousTestDual_mem_negHolderSpace (neg_lt_zero.mpr hκ) _
  have hUniformF : ∀ᵐ ω ∂P,
      TendstoNegHolderUniformlyOn (-κ) I (fun k t => F k ω t) (u ω) atTop := by
    filter_upwards [hUniform] with ω hω
    simpa only [F] using hω
  have hDistB : ∀ᵐ ω ∂P, IsDistribution (u ω (b : ℝ)) := by
    filter_upwards [hLimit] with ω hω
    exact (hω.2.1 (b : ℝ) hbI).1
  have hUniformAtB : ∀ᵐ ω ∂P,
      IsDistribution (u ω (b : ℝ)) ∧
        TendstoNegHolderUniformlyOn (-κ) I (fun k => F k ω) (u ω) atTop := by
    filter_upwards [hDistB, hUniformF] with ω hdist hω
    exact ⟨hdist, hω⟩
  have hFCutoff : ∀ k φ, (fun ω => F k ω (b : ℝ) φ) =ᵐ[P] fun ω =>
      ∑ i, (Λ ((1 / 2 : ℝ) ^ k)
        (testComponentEmbedding (stdOrthonormalBasis ℝ (OneFormVal 𝔤) i) φ) : Ω → ℝ) ω •
          stdOrthonormalBasis ℝ (OneFormVal 𝔤) i := by
    intro k φ
    have hε : 0 < (1 / 2 : ℝ) ^ k := by positivity
    have hCutoff := hI.ae_torusContinuousTestDual_cutoff_eq_tested
      hκ₁ hb hbT hq hρ hε hW (U := V k) (hU := hVmeas k) (hPath := hVpath k)
      (hΛ := hΛ ((1 / 2 : ℝ) ^ k) hε) φ
    have hAtB (ω : Ω) : F k ω (b : ℝ) = torusContinuousTestDual (V k ω) := by
      simp only [F, dite_eq_left hbI, V]
    filter_upwards [hCutoff] with ω hω
    rw [hAtB]
    exact hω
  have hZtested : ∀ φ : testFunctions, (fun ω => Z ω φ) =ᵐ[P] fun ω =>
      ∑ i, (Λ₀ (testComponentEmbedding (stdOrthonormalBasis ℝ (OneFormVal 𝔤) i) φ) :
        Ω → ℝ) ω • stdOrthonormalBasis ℝ (OneFormVal 𝔤) i := hZvector
  have hIdentified := ae_eq_and_mem_negHolderSpace_of_uniformLimit_of_tested_dyadicCutoff
    (stdOrthonormalBasis ℝ (OneFormVal 𝔤)) hκ (by linarith) hbI hRate hF hUniformAtB
    (ae_of_all _ hZdist) hFCutoff hZtested
  have hUcomponent (φ : testFunctions) (i : Fin (Module.finrank ℝ (OneFormVal 𝔤))) :
      (fun ω => inner ℝ (stdOrthonormalBasis ℝ (OneFormVal 𝔤) i) (u ω b φ)) =ᵐ[P]
        (Λ₀ (testComponentEmbedding
          (stdOrthonormalBasis ℝ (OneFormVal 𝔤) i) φ) : Ω → ℝ) := by
    filter_upwards [hIdentified, hZcomponent φ i] with ω hω hcomp
    simpa only [hω.1] using hcomp
  exact ⟨Λ, Λ₀, C, Z, hC, hΛ, hΛ₀, hΛneg, hRate, hZdist, hUcomponent, hIdentified⟩

end YangMillsGlobal

end
