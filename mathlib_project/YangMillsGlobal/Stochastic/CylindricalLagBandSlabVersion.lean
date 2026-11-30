/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalMovingCutoffResponse
public import YangMillsGlobal.Stochastic.CylindricalTimeLocalization

import YangMillsGlobal.Stochastic.CylindricalDyadicIntegralConvergence
import YangMillsGlobal.Stochastic.CylindricalDyadicReconstruction
import YangMillsGlobal.Stochastic.CylindricalKernelLollipopBase
import YangMillsGlobal.Stochastic.CylindricalKernelMovingTerminalTorus
import YangMillsGlobal.Stochastic.CylindricalKernelTerminalRegulator

/-! # Sample-continuous regulated linear bands on a positive terminal slab -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
  {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}

/-- An actual regulated linear band has a jointly measurable, sample-continuous
version in terminal time and position on a positive slab (TeX L11557–11571). -/
theorem IsInitialClassFlow.exists_sampleContinuous_slab_lagLocalizedCurvature
    {S : YMHSetting n 𝔤 V} {κ T a b : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1) (ha : 0 < a) (hab : a ≤ b) (hbT : b ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    {ε N : ℝ} (hε : 0 < ε) (hN : 0 < N) (hW : IsCylindricalWiener 𝓕 P W) :
    ∃ U : (Icc a b × Torus2) × Ω → OneFormVal 𝔤, Measurable U ∧
      (∀ ω, Continuous fun p => U (p, ω)) ∧
      ∀ p : Icc a b × Torus2, ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω)
        (lagLocalizedCovariantHeatKernel q ρ χ ε N p.1 p.2) r p.1)
        (𝓝[>] (0 : ℝ)) (𝓝 (U (p, ω))) := by
  let w (s : ℝ) := rhoEps ρ ε s * χ (N ^ 2 * s)
  have hρe : ContDiff ℝ (⊤ : ℕ∞) (rhoEps ρ ε) := hρ.1.comp (contDiff_const.mul contDiff_id)
  have hw : ContDiff ℝ (⊤ : ℕ∞) w := hρe.mul (hχsmooth.comp (contDiff_const.mul contDiff_id))
  have hw0 (s : ℝ) (hs : s ∈ Icc 0 (ε ^ 2)) : w s = 0 := by
    simp only [w, rhoEps_eq_zero_of_mem_Icc_lag hρ hε hs, zero_mul]
  have hKernel (t : ℝ) (x : Torus2) : (fun s y => w (t - s) • q s y t x) =
      lagLocalizedCovariantHeatKernel q ρ χ ε N t x := by
    funext s y
    rfl
  obtain ⟨_, _, hMoment⟩ := hI.exists_eLpNorm_lagLocalizedCurvature_le hW hκ hT hq
  have hRows (t : Ioc (0 : ℝ) T) (x : Torus2) :
      ∃ F : Fin (Module.finrank ℝ (OneFormVal 𝔤)) → cylindricalIntervalClosure (OneFormVal 𝔤),
        (∀ j, (F j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn (fun s y => w ((t : ℝ) - s) • q s y t x) j 0 t) ∧
        ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω)
          (fun s y => w ((t : ℝ) - s) • q s y t x) r t)
          (𝓝[>] (0 : ℝ)) (𝓝 (hW.cylindricalVectorIntegral F ω)) := by
    obtain ⟨F, hF, hLim, _⟩ := hMoment hρ hχsmooth hχ hSupp ε N hN t ⟨t.2.1.le, t.2.2⟩ x
    rw [← hKernel (t : ℝ) x] at hF hLim
    exact ⟨F, hF, hLim t.2.1⟩
  obtain ⟨U, hUm, hUc, hUL⟩ :=
    hI.exists_sampleContinuous_slab_weightedCurvatureResponse_of_rows hκ ha hab hbT
      hq (w := w) hw hε hw0 hW hRows
  refine ⟨U, hUm, hUc, fun p => ?_⟩
  rw [← hKernel (p.1 : ℝ) p.2]
  exact hUL p

/-- Pointwise path-integral limits identify the physical band version with
every representative of the exact cylindrical rows. -/
theorem IsInitialClassFlow.ae_lagLocalizedCurvature_version_eq_of_rows
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1) {b : ℝ≥0} (hb : 0 < b) (hbT : (b : ℝ) ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    {ε N : ℝ} (hN : 0 < N) (hW : IsCylindricalWiener 𝓕 P W)
    {U X : Torus2 × Ω → OneFormVal 𝔤}
    (hLim : ∀ x : Torus2, ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω)
      (lagLocalizedCovariantHeatKernel q ρ χ ε N b x) r b)
      (𝓝[>] (0 : ℝ)) (𝓝 (U (x, ω))))
    {F : Torus2 → Fin (Module.finrank ℝ (OneFormVal 𝔤)) → cylindricalIntervalClosure (OneFormVal 𝔤)}
    (hF : ∀ x j, (F x j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (lagLocalizedCovariantHeatKernel q ρ χ ε N b x) j 0 b)
    (hX : ∀ x, (fun ω => X (x, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (F x)) :
    ∀ x : Torus2, (fun ω => U (x, ω)) =ᵐ[P] fun ω => X (x, ω) := by
  obtain ⟨_, _, hPoint⟩ := hI.exists_eLpNorm_lagLocalizedCurvature_le hW hκ hT hq
  intro x
  obtain ⟨F', hF', hF'Lim, _⟩ := hPoint hρ hχsmooth hχ hSupp ε N hN b ⟨b.coe_nonneg, hbT⟩ x
  have hEq : F' = F x := funext fun j => Subtype.ext (Lp.ext ((hF' j).trans (hF x j).symm))
  filter_upwards [hLim x, hF'Lim (NNReal.coe_pos.mpr hb), hX x] with ω hUω hFω hXω
  exact (tendsto_nhds_unique hUω hFω).trans (by rw [hEq, ← hXω])

/-- A spatial test of the physical band version is the corresponding tested
Wiener row at the same deterministic terminal time. This transfers the row
moment estimates to every continuous band version constructed on the slab. -/
theorem IsInitialClassFlow.exists_test_row_of_lagLocalizedCurvature_version
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1) {b : ℝ≥0} (hb : 0 < b) (hbT : (b : ℝ) ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    {ε N : ℝ} (hN : 0 < N) (hW : IsCylindricalWiener 𝓕 P W)
    {U : Torus2 × Ω → OneFormVal 𝔤} (hU : Measurable U)
    (hLim : ∀ x : Torus2, ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω)
      (lagLocalizedCovariantHeatKernel q ρ χ ε N b x) r b)
      (𝓝[>] (0 : ℝ)) (𝓝 (U (x, ω)))) (φ : C(Torus2, OneFormVal 𝔤)) :
    ∃ G : cylindricalIntervalClosure (OneFormVal 𝔤),
      (G : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalTimeWindow b (fun z => ∫ x : Torus2,
          (lagLocalizedCovariantHeatKernel q ρ χ ε N b x z.1 z.2).adjoint (φ x)) ∧
      (fun ω => ∫ x, inner ℝ (φ x) (U (x, ω))) =ᵐ[P] (hW.cylindricalIntegration G : Ω → ℝ) ∧
      ∀ p : ℝ, 2 ≤ p →
        eLpNorm (fun ω => ∫ x, inner ℝ (φ x) (U (x, ω))) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (Real.sqrt (p + 2) * ‖G‖) := by
  obtain ⟨F, X, hX, hXRow, hF, hTest⟩ :=
    hI.exists_tested_lagBandCurvatureFamily_sameWiener hκ hT hbT hq hρ hχsmooth hχ hSupp ε hN hW
  obtain ⟨G, _, hIntegral, hG, hMom⟩ := hTest φ
  have hSections := hI.ae_lagLocalizedCurvature_version_eq_of_rows hκ hT hb hbT hq hρ
    hχsmooth hχ hSupp hN hW hLim hF hXRow
  have hSpatial : ∀ᵐ ω ∂P, ∀ᵐ x ∂(volume : Measure Torus2), U (x, ω) = X (x, ω) :=
    (Measure.ae_ae_comm (p := fun x ω => U (x, ω) = X (x, ω))
      (measurableSet_eq_fun hU hX)).1 (ae_of_all _ hSections)
  have hTests : (fun ω => ∫ x, inner ℝ (φ x) (U (x, ω))) =ᵐ[P]
      fun ω => ∫ x, inner ℝ (φ x) (X (x, ω)) := by
    filter_upwards [hSpatial] with ω hω
    exact integral_congr_ae (hω.mono fun x hx => congrArg (inner ℝ (φ x)) hx)
  refine ⟨G, hG, hTests.trans hIntegral, fun p hp => ?_⟩
  rw [eLpNorm_congr_ae hTests]
  exact hMom p hp

omit [IsProbabilityMeasure P] [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)] in
/-- Pointwise versions of the actual cutoff and lag bands identify the finite
reconstruction, zero bands and stabilized bands on a single event. A slab
that contains time zero uses the exact zero values on its initial face. -/
theorem IsCylindricalWiener.ae_sampleContinuous_slab_dyadicCutoff_and_bands_of_fundamentalSol
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {W : Ω → ℝ → TestDual E} (hW : IsCylindricalWiener 𝓕 P W)
    {T a b : ℝ} {L : ℝ → (Torus2 → E) → Torus2 → E}
    (hT : T ≤ 1) (ha : 0 ≤ a) (hbT : b ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hq : IsFundamentalSolOn L T q)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (hPart : ∀ u ∈ Ioc (0 : ℝ) 1, (∑' j : ℕ, χ (((2 : ℝ) ^ j) ^ 2 * u)) = 1)
    {U : ℕ → (Icc a b × Torus2) × Ω → E}
    {V : ℕ → ℕ → (Icc a b × Torus2) × Ω → E}
    (hUc : ∀ k ω, Continuous fun p => U k (p, ω))
    (hVc : ∀ k j ω, Continuous fun p => V k j (p, ω))
    (hU0 : ∀ k (p : Icc a b × Torus2), (p.1 : ℝ) = 0 → ∀ᵐ ω ∂P, U k (p, ω) = 0)
    (hV0 : ∀ k j (p : Icc a b × Torus2), (p.1 : ℝ) = 0 → ∀ᵐ ω ∂P, V k j (p, ω) = 0)
    (hUL : ∀ k (p : Icc a b × Torus2), 0 < (p.1 : ℝ) → ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω)
        (fun s y => rhoEps ρ ((1 / 2 : ℝ) ^ k) ((p.1 : ℝ) - s) • q s y p.1 p.2) r p.1)
        (𝓝[>] (0 : ℝ)) (𝓝 (U k (p, ω))))
    (hVL : ∀ k j (p : Icc a b × Torus2), 0 < (p.1 : ℝ) → ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω)
        (lagLocalizedCovariantHeatKernel q ρ χ ((1 / 2 : ℝ) ^ k) ((2 : ℝ) ^ j) p.1 p.2) r p.1)
        (𝓝[>] (0 : ℝ)) (𝓝 (V k j (p, ω)))) :
    let Q := Icc a b × Torus2
    ∀ᵐ ω ∂P, (∀ k (p : Q), U k (p, ω) = ∑ j ∈ Finset.range (k + 2), V k j (p, ω)) ∧
      (∀ k j, k + 2 ≤ j → ∀ p : Q, V k j (p, ω) = 0) ∧
      (∀ k j, j + 3 ≤ k → ∀ p : Q, V k j (p, ω) = V (j + 3) j (p, ω)) := by
  intro Q
  have ht (p : Q) (hp : 0 < (p.1 : ℝ)) : (p.1 : ℝ) ∈ Ioc 0 T :=
    ⟨hp, p.1.2.2.trans hbT⟩
  have hSum := ae_forall_eq_of_continuous_of_forall_ae_eq (P := P)
    (fun (k : ℕ) (p : Q) ω => U k (p, ω))
    (fun k p ω => ∑ j ∈ Finset.range (k + 2), V k j (p, ω)) hUc
    (fun k ω => continuous_finsetSum _ fun j _ => hVc k j ω) (fun k p => by
      by_cases hp : 0 < (p.1 : ℝ)
      · filter_upwards [hUL k p hp, hW.ae_tendsto_noisePathIntegral_dyadic_reconstruction hT hq hρ
            hχsmooth hSupp hPart k (ht p hp) p.2 (fun j ω => V k j (p, ω))
            (fun j _ => hVL k j p hp)] with ω hU hV
        exact tendsto_nhds_unique hU hV
      · have hz := le_antisymm (le_of_not_gt hp) (ha.trans p.1.2.1)
        filter_upwards [hU0 k p hz, ae_all_iff.2 (fun j => hV0 k j p hz)] with ω hU hV
        simp only [hU, hV, Finset.sum_const_zero])
  let High := {k : ℕ × ℕ // k.1 + 2 ≤ k.2}
  let Fine := {k : ℕ × ℕ // k.2 + 3 ≤ k.1}
  have hZero := ae_forall_eq_of_continuous_of_forall_ae_eq (P := P)
    (fun (k : High) (p : Q) ω => V k.1.1 k.1.2 (p, ω)) (fun _ _ _ => 0)
    (fun k ω => hVc k.1.1 k.1.2 ω) (fun _ _ => continuous_const) (fun k p => by
      by_cases hp : 0 < (p.1 : ℝ)
      · have hK := lagLocalizedCovariantHeatKernel_dyadic_eq_zero q hρ hSupp k.2 p.1 p.2
        filter_upwards [hVL k.1.1 k.1.2 p hp] with ω hV
        rw [hK] at hV
        apply tendsto_nhds_unique hV
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hp)] with r hr
        let Z : ℝ → Torus2 → E →L[ℝ] E := fun _ _ => 0
        have hWin := noisePathIntegral_eq_of_zero_upper_strip (W ω) Z (u := r) le_rfl hr.le
          (fun _ _ _ => rfl)
        change 0 = noisePathIntegral (W ω) Z r p.1
        rw [hWin]
        simp only [noisePathIntegral, sub_self, intervalIntegral.integral_same]
      · exact hV0 k.1.1 k.1.2 p (le_antisymm (le_of_not_gt hp) (ha.trans p.1.2.1)))
  have hPlateau := ae_forall_eq_of_continuous_of_forall_ae_eq (P := P)
    (fun (k : Fine) (p : Q) ω => V k.1.1 k.1.2 (p, ω))
    (fun k p ω => V (k.1.2 + 3) k.1.2 (p, ω))
    (fun k ω => hVc k.1.1 k.1.2 ω) (fun k ω => hVc (k.1.2 + 3) k.1.2 ω)
    (fun k p => by
      by_cases hp : 0 < (p.1 : ℝ)
      · filter_upwards [hVL k.1.1 k.1.2 p hp, hVL (k.1.2 + 3) k.1.2 p hp] with ω hV hRef
        rw [lagLocalizedCovariantHeatKernel_dyadic_eq_unregulated q hρ hSupp k.2 p.1 p.2] at hV
        rw [lagLocalizedCovariantHeatKernel_dyadic_eq_unregulated q hρ hSupp
          (j := k.1.2) le_rfl p.1 p.2] at hRef
        exact tendsto_nhds_unique hV hRef
      · have hz := le_antisymm (le_of_not_gt hp) (ha.trans p.1.2.1)
        filter_upwards [hV0 k.1.1 k.1.2 p hz, hV0 (k.1.2 + 3) k.1.2 p hz] with ω hV hRef
        exact hV.trans hRef.symm)
  filter_upwards [hSum, hZero, hPlateau] with ω hω hZ hP
  exact ⟨hω, fun k j hk => hZ ⟨(k, j), hk⟩, fun k j hk => hP ⟨(k, j), hk⟩⟩

omit [IsProbabilityMeasure P] [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)] in
/-- The actual curvature cutoffs and lag bands obey the finite reconstruction,
zero, and stabilization identities on a single event. -/
theorem IsCylindricalWiener.ae_sampleContinuous_slab_dyadicCutoff_and_bands
    (hW : IsCylindricalWiener 𝓕 P W)
    {S : YMHSetting n 𝔤 V} {T a b : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hT : T ≤ 1) (ha : 0 ≤ a) (hbT : b ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (hPart : ∀ u ∈ Ioc (0 : ℝ) 1, (∑' j : ℕ, χ (((2 : ℝ) ^ j) ^ 2 * u)) = 1)
    {U : ℕ → (Icc a b × Torus2) × Ω → OneFormVal 𝔤}
    {V : ℕ → ℕ → (Icc a b × Torus2) × Ω → OneFormVal 𝔤}
    (hUc : ∀ k ω, Continuous fun p => U k (p, ω))
    (hVc : ∀ k j ω, Continuous fun p => V k j (p, ω))
    (hU0 : ∀ k (p : Icc a b × Torus2), (p.1 : ℝ) = 0 → ∀ᵐ ω ∂P, U k (p, ω) = 0)
    (hV0 : ∀ k j (p : Icc a b × Torus2), (p.1 : ℝ) = 0 → ∀ᵐ ω ∂P, V k j (p, ω) = 0)
    (hUL : ∀ k (p : Icc a b × Torus2), 0 < (p.1 : ℝ) → ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω)
        (fun s y => rhoEps ρ ((1 / 2 : ℝ) ^ k) ((p.1 : ℝ) - s) • q s y p.1 p.2) r p.1)
        (𝓝[>] (0 : ℝ)) (𝓝 (U k (p, ω))))
    (hVL : ∀ k j (p : Icc a b × Torus2), 0 < (p.1 : ℝ) → ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω)
        (lagLocalizedCovariantHeatKernel q ρ χ ((1 / 2 : ℝ) ^ k) ((2 : ℝ) ^ j) p.1 p.2) r p.1)
        (𝓝[>] (0 : ℝ)) (𝓝 (V k j (p, ω)))) :
    let Q := Icc a b × Torus2
    ∀ᵐ ω ∂P, (∀ k (p : Q), U k (p, ω) = ∑ j ∈ Finset.range (k + 2), V k j (p, ω)) ∧
      (∀ k j, k + 2 ≤ j → ∀ p : Q, V k j (p, ω) = 0) ∧
      (∀ k j, j + 3 ≤ k → ∀ p : Q, V k j (p, ω) = V (j + 3) j (p, ω)) :=
  hW.ae_sampleContinuous_slab_dyadicCutoff_and_bands_of_fundamentalSol
    hT ha hbT (show IsFundamentalSolOn _ T q from hq) hρ hχsmooth hSupp hPart
    hUc hVc hU0 hV0 hUL hVL

/-- On a common event the sample-continuous regulated linear field is the
finite sum of its actual dyadic bands, and the bands obey the cutoff zero
and plateau identities simultaneously on the slab (TeX L11557–11571). -/
theorem IsInitialClassFlow.exists_sampleContinuous_slab_dyadicCutoff_and_bands
    {S : YMHSetting n 𝔤 V} {κ T a b : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1) (ha : 0 < a) (hab : a ≤ b) (hbT : b ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (hPart : ∀ u ∈ Ioc (0 : ℝ) 1, (∑' j : ℕ, χ (((2 : ℝ) ^ j) ^ 2 * u)) = 1)
    (hW : IsCylindricalWiener 𝓕 P W) :
    let Q := Icc a b × Torus2
    ∃ (U : ℕ → Q × Ω → OneFormVal 𝔤) (V : ℕ → ℕ → Q × Ω → OneFormVal 𝔤),
      (∀ k, Measurable (U k) ∧ ∀ ω, Continuous fun p => U k (p, ω)) ∧
      (∀ k j, Measurable (V k j) ∧ ∀ ω, Continuous fun p => V k j (p, ω)) ∧
      (∀ k (p : Q), ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω)
        (fun s y => rhoEps ρ ((1 / 2 : ℝ) ^ k) ((p.1 : ℝ) - s) • q s y p.1 p.2) r p.1)
        (𝓝[>] (0 : ℝ)) (𝓝 (U k (p, ω)))) ∧
      (∀ k j (p : Q), ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω)
        (lagLocalizedCovariantHeatKernel q ρ χ ((1 / 2 : ℝ) ^ k) ((2 : ℝ) ^ j) p.1 p.2) r p.1)
        (𝓝[>] (0 : ℝ)) (𝓝 (V k j (p, ω)))) ∧
      (∀ᵐ ω ∂P, (∀ k (p : Q), U k (p, ω) = ∑ j ∈ Finset.range (k + 2), V k j (p, ω)) ∧
        (∀ k j, k + 2 ≤ j → ∀ p : Q, V k j (p, ω) = 0) ∧
        (∀ k j, j + 3 ≤ k → ∀ p : Q, V k j (p, ω) = V (j + 3) j (p, ω))) := by
  intro Q
  choose U hUm hUc hUL using fun k : ℕ =>
    hI.exists_sampleContinuous_slab_cutoffCurvatureResponse hκ ha hab hbT hq hρ
      (ε := (1 / 2 : ℝ) ^ k) (by positivity) hW
  choose V hVm hVc hVL using fun k j : ℕ =>
    hI.exists_sampleContinuous_slab_lagLocalizedCurvature hκ hT ha hab hbT hq hρ
      hχsmooth hχ hSupp (ε := (1 / 2 : ℝ) ^ k) (N := (2 : ℝ) ^ j)
      (by positivity) (by positivity) hW
  refine ⟨U, V, fun k => ⟨hUm k, hUc k⟩, fun k j => ⟨hVm k j, hVc k j⟩, hUL, hVL, ?_⟩
  have hNoZero (p : Q) : (p.1 : ℝ) ≠ 0 := (ha.trans_le p.1.2.1).ne'
  exact hW.ae_sampleContinuous_slab_dyadicCutoff_and_bands hT ha.le hbT hq hρ hχsmooth hSupp
    hPart hUc hVc (fun _ p hp => (hNoZero p hp).elim) (fun _ _ p hp => (hNoZero p hp).elim)
    (fun k p _ => hUL k p) (fun k j p _ => hVL k j p)

end YangMillsGlobal

end
