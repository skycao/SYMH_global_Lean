/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalLagBandClosedSlab
public import YangMillsGlobal.Stochastic.CylindricalLagBandSlabControl
public import YangMillsGlobal.Frozen.Analysis.IsContNegHolderOn
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass

import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Gauge.HolderMultiplierExtension

/-! # Convergence of the actual dyadic curvature cutoffs on the closed slab -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

private theorem isContNegHolderOn_torusContinuousTestDual
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α : ℝ} (hα : α < 0) {I : Set ℝ} {f : ℝ → C(Torus2, E)} (hf : ContinuousOn f I) :
    IsContNegHolderOn α I (fun t => torusContinuousTestDual (f t)) := by
  refine ⟨fun s _ => torusContinuousTestDual_mem_negHolderSpace hα (f s), fun t ht => ?_⟩
  have hLim : Tendsto (fun s => ‖f s - f t‖) (𝓝[I] t) (𝓝 0) := by
    simpa only [sub_self, norm_zero] using ((hf t ht).sub_const (f t)).norm
  have hLimE : Tendsto (fun s => ENNReal.ofReal ‖f s - f t‖) (𝓝[I] t) (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hLim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLimE
    (fun _ => zero_le) fun s => ?_
  exact negHolderNorm_sub_le_of_isRepresentedBy hα (f s) (f t)
    (isRepresentedBy_torusContinuousTestDual (f s)) (isRepresentedBy_torusContinuousTestDual (f t))

private theorem isContNegHolderOn_of_tendstoNegHolderUniformlyOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α : ℝ} (hα : α < 0) {I : Set ℝ} {F : ℕ → ℝ → TestDual E} {u : ℝ → TestDual E}
    (hF : ∀ k, IsContNegHolderOn α I (F k)) (hu : ∀ s ∈ I, IsDistribution (u s))
    (hLim : TendstoNegHolderUniformlyOn α I F u atTop) :
    IsContNegHolderOn α I u := by
  have hDist (s : ℝ) (hs : s ∈ I) (k : ℕ) :
      negHolderNorm α (F k s - u s) ≤ ⨆ t ∈ I, negHolderNorm α (F k t - u t) :=
    le_iSup₂_of_le s hs le_rfl
  refine ⟨fun t ht => mem_negHolderSpace_of_tendsto_negHolderNorm hα (fun k => (hF k).1 t ht)
    (hu t ht) (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim
        (fun _ => zero_le) (fun k => hDist t ht k)), fun t ht => ?_⟩
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have hε₂ : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hε₄ : 0 < ε / 2 / 2 := ENNReal.half_pos hε₂.ne'
  obtain ⟨k, hk⟩ := (ENNReal.tendsto_nhds_zero.mp hLim _ hε₄).exists
  have hFk (s : ℝ) (hs : s ∈ I) : IsDistribution (F k s) := ((hF k).1 s hs).1
  filter_upwards [eventually_mem_nhdsWithin,
    ENNReal.tendsto_nhds_zero.mp ((hF k).2 t ht) _ hε₂] with s hs hc
  have hrev : negHolderNorm α (u s - F k s) ≤ ε / 2 / 2 := by
    rw [← neg_sub (F k s) (u s), negHolderNorm_neg]
    exact (hDist s hs k).trans hk
  calc
    _ ≤ negHolderNorm α (u s - F k s) + negHolderNorm α (F k s - u t) :=
      negHolderNorm_sub_triangle hα (hu s hs) (hu t ht) (hFk s hs)
    _ ≤ negHolderNorm α (u s - F k s) +
        (negHolderNorm α (F k s - F k t) + negHolderNorm α (F k t - u t)) :=
      add_le_add le_rfl (negHolderNorm_sub_triangle hα (hFk s hs) (hu t ht) (hFk t ht))
    _ ≤ ε / 2 / 2 + (ε / 2 + ε / 2 / 2) :=
      add_le_add hrev (add_le_add hc ((hDist t ht k).trans hk))
    _ = ε := by rw [add_left_comm, ENNReal.add_halves, ENNReal.add_halves]

/-- Summable majorants for actual sample-continuous band versions transfer
the exact finite reconstruction to a continuous negative Hölder cutoff limit. -/
theorem exists_cutoffLimit_of_sampleContinuous_dyadicReconstruction
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {κ a b : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2)
    {U : ℕ → (Icc a b × Torus2) × Ω → E}
    {Y : ℕ → ℕ → (Icc a b × Torus2) × Ω → E}
    (hUc : ∀ k ω, Continuous fun p => U k (p, ω))
    (hYc : ∀ k j ω, Continuous fun p => Y k j (p, ω))
    (hRecon : ∀ᵐ ω ∂P,
      (∀ k (p : Icc a b × Torus2), U k (p, ω) = ∑ j ∈ Finset.range (k + 2), Y k j (p, ω)) ∧
      (∀ k j, k + 2 ≤ j → ∀ p : Icc a b × Torus2, Y k j (p, ω) = 0) ∧
      (∀ k j, j + 3 ≤ k → ∀ p : Icc a b × Torus2, Y k j (p, ω) = Y (j + 3) j (p, ω)))
    {D : ℕ → ℕ → Ω → ℝ≥0∞} {c : ℕ → ℝ≥0∞}
    (hc : ∑' j, c j ≠ ⊤) (hDm : ∀ k j, AEMeasurable (D k j) P)
    (hDom : ∀ k j ω (t : Icc a b), negHolderNorm (-κ) (torusContinuousTestDual
      ⟨fun x => Y k j ((t, x), ω),
        (hYc k j ω).comp (continuous_const.prodMk continuous_id)⟩) ≤ D k j ω)
    (hInt : ∀ k j, (∫⁻ ω, D k j ω ∂P) ≤ c j) :
    let I := Icc a b
    ∃ u : Ω → ℝ → TestDual E, ∀ᵐ ω ∂P,
      (∀ t ∈ I, IsDistribution (u ω t) ∧ negHolderNorm (-κ) (u ω t) ≠ ⊤) ∧
      IsContNegHolderOn (-κ) I (u ω) ∧
      TendstoNegHolderUniformlyOn (-κ) I
        (fun k t => if ht : t ∈ I then torusContinuousTestDual
          ⟨fun x => U k ((⟨t, ht⟩, x), ω),
            (hUc k ω).comp (continuous_const.prodMk continuous_id)⟩ else 0) (u ω) atTop := by
  classical
  intro I
  let A (k j : ℕ) (ω : Ω) (t : ℝ) : TestDual (E) :=
    if ht : t ∈ I then torusContinuousTestDual
      ⟨fun x => Y k j ((⟨t, ht⟩, x), ω),
        (hYc k j ω).comp (continuous_const.prodMk continuous_id)⟩ else 0
  have hA (k j : ℕ) : ∀ᵐ ω ∂P, (⨆ t ∈ I, negHolderNorm (-κ) (A k j ω t)) ≤ D k j ω :=
    ae_of_all _ fun ω => iSup₂_le fun t ht => by
      simpa only [A, dite_eq_left ht] using hDom k j ω ⟨t, ht⟩
  have hA0 (k j : ℕ) (hk : k + 2 ≤ j) : ∀ᵐ ω ∂P, ∀ t ∈ I, A k j ω t = 0 := by
    filter_upwards [hRecon] with ω hω t ht
    simp only [A, dite_eq_left ht]
    have hEq : (⟨fun x => Y k j ((⟨t, ht⟩, x), ω),
        (hYc k j ω).comp (continuous_const.prodMk continuous_id)⟩ :
        C(Torus2, E)) = 0 := by
      apply ContinuousMap.ext
      intro x
      exact hω.2.1 k j hk (⟨t, ht⟩, x)
    rw [hEq, map_zero]
  have hAP (k j : ℕ) (hk : j + 3 ≤ k) : ∀ᵐ ω ∂P, ∀ t ∈ I,
      A k j ω t = A (j + 3) j ω t := by
    filter_upwards [hRecon] with ω hω t ht
    simp only [A, dite_eq_left ht]
    congr 1
    apply ContinuousMap.ext
    intro x
    exact hω.2.2 k j hk (⟨t, ht⟩, x)
  obtain ⟨u, hu⟩ := ae_tendstoNegHolderUniformlyOn_of_dyadic_band_majorant_lintegral_le
    hκ hκ₂ A D c hc hDm hA hInt hA0 hAP
  refine ⟨u, ?_⟩
  filter_upwards [hu, hRecon] with ω hω hωR
  let F (k : ℕ) (t : I) : C(Torus2, E) :=
    ⟨fun x => U k ((t, x), ω), (hUc k ω).comp (continuous_const.prodMk continuous_id)⟩
  let f (k : ℕ) (t : ℝ) : C(Torus2, E) := if ht : t ∈ I then F k ⟨t, ht⟩ else 0
  let B (k : ℕ) (t : ℝ) := torusContinuousTestDual (f k t)
  have hB (k : ℕ) (t : ℝ) :
      B k t = if ht : t ∈ I then torusContinuousTestDual (F k ⟨t, ht⟩) else 0 := by
    by_cases ht : t ∈ I <;> simp [B, f, ht]
  have hContF (k : ℕ) : Continuous (F k) :=
    ContinuousMap.continuous_of_continuous_uncurry (F k) (hUc k ω)
  have hCont (k : ℕ) : IsContNegHolderOn (-κ) I (B k) := by
    apply isContNegHolderOn_torusContinuousTestDual (neg_lt_zero.mpr hκ)
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : I.domRestrict (f k) = F k := funext fun t => dite_eq_left t.property
    rw [hEq]
    exact hContF k
  have hUniform : TendstoNegHolderUniformlyOn (-κ) I B (u ω) atTop := by
    unfold TendstoNegHolderUniformlyOn at *
    refine hω.2.congr' (Eventually.of_forall fun k => ?_)
    refine iSup_congr fun t => iSup_congr fun ht => ?_
    dsimp only
    have hSum : (∑ j ∈ Finset.range (k + 2), A k j ω t) = B k t := by
      rw [hB, dite_eq_left ht]
      simp only [A, dite_eq_left ht, ← map_sum]
      congr 1
      apply ContinuousMap.ext
      intro x
      simpa only [F, ContinuousMap.sum_apply, ContinuousMap.coe_mk] using
        (hωR.1 k (⟨t, ht⟩, x)).symm
    rw [hSum]
  refine ⟨hω.1, isContNegHolderOn_of_tendstoNegHolderUniformlyOn
    (neg_lt_zero.mpr hκ) hCont (fun t ht => (hω.1 t ht).1) hUniform, ?_⟩
  simpa only [B, f, F, apply_dite, map_zero] using hUniform

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
  {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}

/-- The actual dyadic cutoff linear curvature responses converge almost surely
uniformly in the ordinary negative Hölder norm on the closed terminal slab.
Each continuous regulated field is identified pointwise with the lower-cutoff
limit of the pathwise integral (TeX L11551–11571). -/
theorem IsInitialClassFlow.exists_ae_dyadicCutoffCurvatureResponse_negHolderUniformLimit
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
      ∀ᵐ ω ∂P,
        (∀ k (p : Q), (p.1 : ℝ) = 0 → U k (p, ω) = 0) ∧
        (∀ t ∈ I, IsDistribution (u ω t) ∧ negHolderNorm (-κ) (u ω t) ≠ ⊤) ∧
        IsContNegHolderOn (-κ) I (u ω) ∧
        TendstoNegHolderUniformlyOn (-κ) I
          (fun k t => if ht : t ∈ I then torusContinuousTestDual
            ⟨fun x => U k ((⟨t, ht⟩, x), ω),
              (hUc k ω).comp (continuous_const.prodMk continuous_id)⟩ else 0) (u ω) atTop := by
  classical
  intro I Q
  obtain ⟨hχsmooth, hχunit, hSupp, hPart⟩ := hχ
  obtain ⟨C₀, hC₀⟩ :=
    (eventually_exists_lagBand_slab_negHolder_majorant (P := P) (𝓕 := 𝓕) (W := W) S).exists
  obtain ⟨C, hC, hMajorant⟩ := hC₀ hχsmooth hχunit hSupp hκ hκ₁
  let M := gronwallPertLoss S C₀ T B 2
  let r₀ := (2 : ℝ) ^ (-κ / 4)
  have hr₀ : 0 ≤ r₀ := Real.rpow_nonneg (by norm_num) _
  have hr₁ : r₀ < 1 := by
    dsimp only [r₀]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [hκ])
  have hN (j : ℕ) : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hPow (j : ℕ) : ((2 : ℝ) ^ j) ^ (-κ / 4) = r₀ ^ j := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
      Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  choose U hUm hUc hUzero hUL using fun k : ℕ =>
    hI.exists_sampleContinuous_closedSlab_cutoffCurvatureResponse hκ₁ hT₀ le_rfl hq hρ
      (ε := (1 / 2 : ℝ) ^ k) (by positivity) hW
  let c (j : ℕ) := ENNReal.ofReal ((C * M.toReal) * r₀ ^ j)
  have hBand (k j : ℕ) : ∃ (Y : Q × Ω → OneFormVal 𝔤)
      (hYc : ∀ ω, Continuous fun p => Y (p, ω)),
      (∀ᵐ ω ∂P, ∀ p : Q, (p.1 : ℝ) = 0 → Y (p, ω) = 0) ∧
      (∀ (p : Q), 0 < (p.1 : ℝ) → ∀ᵐ ω ∂P, Tendsto
        (fun r => noisePathIntegral (W ω)
          (lagLocalizedCovariantHeatKernel q ρ χ ((1 / 2 : ℝ) ^ k) ((2 : ℝ) ^ j) p.1 p.2) r p.1)
        (𝓝[>] (0 : ℝ)) (𝓝 (Y (p, ω)))) ∧
      ∃ D : Ω → ℝ≥0∞, AEMeasurable D P ∧
        (∀ ω (t : I), negHolderNorm (-κ) (torusContinuousTestDual
          ⟨fun x => Y ((t, x), ω), (hYc ω).comp (continuous_const.prodMk continuous_id)⟩) ≤ D ω) ∧
        (∫⁻ ω, D ω ∂P) ≤ c j := by
    let N := (2 : ℝ) ^ j
    let ε := (1 / 2 : ℝ) ^ k
    have hN₀ : 0 < N := zero_lt_one.trans_le (hN j)
    have hε : 0 < ε := by dsimp only [ε]; positivity
    let a := min T (1 / (32 * N ^ 2))
    have ha : 0 < a := lt_min hT₀ (by positivity)
    have hab : a ≤ T := min_le_left _ _
    let clamp (p : Q) : Icc a T × Torus2 :=
      (⟨max (p.1 : ℝ) a, le_max_right _ _, max_le p.1.2.2 hab⟩, p.2)
    obtain ⟨Y, hYm, hYc, hYL, _hZm, hZc, hZ0, hZL⟩ :=
      hI.exists_sampleContinuous_closedSlab_lagLocalizedCurvature hκ₁ hT hT₀ le_rfl hq
        hρ hχsmooth hχunit hSupp hε hN₀ hW
    let Z (p : Q × Ω) := Y (clamp p.1, p.2)
    obtain ⟨_, hMaj⟩ := hMajorant hI hT ha hab le_rfl hq
    obtain ⟨D, hD, hDom, hInt⟩ := hMaj hρ hε (hN j) hW hYm hYc hYL
    refine ⟨Z, hZc, ?_, hZL, D, hD, ?_, ?_⟩
    · filter_upwards [hZ0] with ω hω p hp
      exact hω p (by rw [hp]; exact ha.le)
    · intro ω t
      exact hDom ω (clamp (t, 0)).1
    · exact hInt.trans_eq (by dsimp only [c, M, N]; rw [hPow])
  choose Y hYc hY0 hYL D hDm hDom hInt using hBand
  have hU0 (k : ℕ) : ∀ᵐ ω ∂P, ∀ p : Q, (p.1 : ℝ) = 0 → U k (p, ω) = 0 := by
    filter_upwards [hUzero k] with ω hω p hp
    exact hω p (by rw [hp]; exact le_min hT₀.le (sq_nonneg _))
  have hRecon := hW.ae_sampleContinuous_slab_dyadicCutoff_and_bands
    hT (a := 0) le_rfl (b := T) le_rfl hq hρ hχsmooth hSupp hPart hUc hYc
    (fun k p hp => (hU0 k).mono fun _ hz => hz p hp)
    (fun k j p hp => (hY0 k j).mono fun _ hz => hz p hp)
    hUL hYL
  have hc : ∑' j, c j ≠ ⊤ := by
    dsimp only [c]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun j => mul_nonneg (mul_nonneg hC.le ENNReal.toReal_nonneg) (pow_nonneg hr₀ j))
      ((summable_geometric_of_lt_one hr₀ hr₁).mul_left (C * M.toReal))]
    exact ENNReal.ofReal_ne_top
  let : CompleteSpace (OneFormVal 𝔤) := FiniteDimensional.complete ℝ _
  obtain ⟨u, hu⟩ := exists_cutoffLimit_of_sampleContinuous_dyadicReconstruction
    hκ (hκ₁.le.trans (by norm_num)) hUc hYc hRecon hc hDm hDom hInt
  exact ⟨U, u, hUc, hUm, hUL, by
    filter_upwards [hu, ae_all_iff.2 hU0] with ω hω hω0
    exact ⟨hω0, hω⟩⟩

end YangMillsGlobal

end
