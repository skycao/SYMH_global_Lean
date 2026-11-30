/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalRestartRawKernelJets

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Pathwise continuity of the actual regularized restart integral -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Interval

namespace YangMillsGlobal

variable {Y Ω : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] {mΩ : MeasurableSpace Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W : Ω → ℝ → TestDual Y}

private theorem continuousOn_prod_of_uniform_second_param {P₀ E : Type*}
    [PseudoMetricSpace P₀] [PseudoMetricSpace E] {F : ℝ × P₀ → E}
    {A : Set ℝ} {B : Set P₀}
    (h₁ : ∀ u, ContinuousOn (fun s => F (s, u)) A)
    (h₂ : ∀ ε > 0, ∃ δ > 0, ∀ s ∈ A, ∀ u ∈ B, ∀ v ∈ B,
      dist u v < δ → dist (F (s, u)) (F (s, v)) < ε) :
    ContinuousOn F (A ×ˢ B) := by
  refine Metric.continuousOn_iff.2 fun p hp ε hε => ?_
  obtain ⟨δ₁, hδ₁, hmod⟩ := h₂ (ε / 2) (by positivity)
  obtain ⟨δ₂, hδ₂, ht⟩ := Metric.continuousOn_iff.1 (h₁ p.2) p.1 hp.1 (ε / 2)
    (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq hdist => ?_⟩
  rw [Prod.dist_eq] at hdist
  have hfst : dist q.1 p.1 < δ₂ :=
    ((le_max_left _ _).trans_lt hdist).trans_le (min_le_right _ _)
  have hsnd : dist q.2 p.2 < δ₁ :=
    ((le_max_right _ _).trans_lt hdist).trans_le (min_le_left _ _)
  exact (dist_triangle _ (F (q.1, p.2)) _).trans_lt
    ((add_lt_add (hmod q.1 hq.1 q.2 hq.2 p.2 hp.2 hsnd) (ht q.1 hq.1 hfst)).trans_eq
      (by ring))

private theorem exists_pathwise_cNorm_bound (hW : IsCylindricalWiener 𝓕 P W)
    (ω : Ω) (r t : ℝ≥0) :
    ∃ (k : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ s ∈ Icc (r : ℝ) (t : ℝ),
      ∀ (ψ : testFunctions), ‖W ω s ψ‖ ≤ B * cNorm k ψ := by
  obtain ⟨k, C, hC⟩ := hW.isDistribution ω t
  refine ⟨k, max C 0, le_max_right _ _, fun s hs ψ => ?_⟩
  have hcoe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal _ (r.coe_nonneg.trans hs.1)
  have hs' : s.toNNReal ≤ t := NNReal.coe_le_coe.mp (by rw [hcoe]; exact hs.2)
  have h := hC s.toNNReal hs' ψ
  rw [hcoe] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (Finset.sum_nonneg fun _ _ => Real.iSup_nonneg fun _ => norm_nonneg _))

private noncomputable def restartTestSlice {P₀ : Type*} (f : P₀ → Torus2 → ℝ)
    (p : P₀) : testFunctions :=
  open Classical in if h : f p ∈ testFunctions then ⟨f p, h⟩ else 0

private theorem coe_restartTestSlice {P₀ : Type*} {f : P₀ → Torus2 → ℝ} {p : P₀}
    (h : f p ∈ testFunctions) : (restartTestSlice f p : Torus2 → ℝ) = f p := by
  simp only [restartTestSlice, dite_eq_left h]

private theorem continuousOn_apply_varyingTest_param {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (hW : IsCylindricalWiener 𝓕 P W) (ω : Ω)
    (φ : H → testFunctions) {D S : Set H}
    (hD : UniqueDiffOn ℝ D) (hS : IsCompact S) (hSD : S ⊆ D)
    {r t : ℝ≥0}
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : H × (Fin 2 → ℝ) =>
        (φ p.1 : Torus2 → ℝ) (torusProj p.2)) (D ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × H => W ω p.1 (φ p.2))
      (Icc (r : ℝ) (t : ℝ) ×ˢ S) := by
  refine continuousOn_prod_of_uniform_second_param (F := fun p : ℝ × H =>
    W ω p.1 (φ p.2)) ?_ ?_
  · intro u
    refine ((hW.continuous ω (φ u)).comp continuous_real_toNNReal).continuousOn.congr ?_
    intro s hs
    change W ω s (φ u) = W ω (s.toNNReal : ℝ) (φ u)
    rw [Real.coe_toNNReal _ (r.coe_nonneg.trans hs.1)]
  · obtain ⟨k, B, hB, hw⟩ := exists_pathwise_cNorm_bound hW ω r t
    intro ε hε
    let η := ε / (B + 1)
    have hη : 0 < η := div_pos hε (by positivity)
    have hηB : B * η < ε := by
      have he : η * (B + 1) = ε := div_mul_cancel₀ _ (by positivity)
      nlinarith only [he, hη]
    have hφ' : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : H × (Fin 2 → ℝ) =>
          (fun u => (φ u : Torus2 → ℝ)) p.1 (torusProj p.2)) (D ×ˢ univ) := by
      simpa using hφ
    obtain ⟨δ, hδ, ht⟩ := exists_cNorm_sub_le_of_contDiffOn_compact
      (f := fun u => (φ u : Torus2 → ℝ)) hD hS hSD hφ' k hη
    refine ⟨δ, hδ, fun s hs u hu v hv huv => ?_⟩
    change dist (W ω s (φ u)) (W ω s (φ v)) < ε
    rw [dist_eq_norm, ← map_sub]
    have hn : cNorm k (φ u - φ v : testFunctions) ≤ η := ht u hu v hv huv
    calc
      ‖W ω s (φ u - φ v)‖ ≤ B * cNorm k (φ u - φ v : testFunctions) := hw s hs _
      _ ≤ B * η := mul_le_mul_of_nonneg_left hn hB
      _ < ε := hηB

/-- Pairing a jointly smooth operator kernel with a fixed Wiener path is
continuous when evaluation time and parameters in an arbitrary normed space
vary over a compact subset of a uniquely differentiable domain. -/
theorem IsCylindricalWiener.continuousOn_pairKernel_varying_general_param
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (hW : IsCylindricalWiener 𝓕 P W) (ω : Ω)
    (K : H → Torus2 → Y →L[ℝ] Y) {D : Set H}
    (hD : UniqueDiffOn ℝ D) {r t : ℝ≥0} {S : Set H}
    (hS : IsCompact S) (hSD : S ⊆ D)
    (hK : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : H × (Fin 2 → ℝ) => K p.1 (torusProj p.2)) (D ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × H => pairKernel (W ω p.1) (K p.2))
      (Icc (r : ℝ) (t : ℝ) ×ˢ S) := by
  let b := stdOrthonormalBasis ℝ Y
  let m (i j : Fin (Module.finrank ℝ Y)) (u : H) (y : Torus2) :=
    inner ℝ (b j) (K u y (b i))
  have hm (i j : Fin (Module.finrank ℝ Y)) :
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : H × (Fin 2 → ℝ) => m i j p.1 (torusProj p.2))
        (D ×ˢ (univ : Set (Fin 2 → ℝ))) :=
    (innerSL ℝ (b j)).contDiff.comp_contDiffOn
      ((ContinuousLinearMap.apply ℝ Y (b i)).contDiff.comp_contDiffOn hK)
  have hφ (i j : Fin (Module.finrank ℝ Y)) :
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : H × (Fin 2 → ℝ) =>
          (restartTestSlice (m i j) p.1 : Torus2 → ℝ) (torusProj p.2))
        (D ×ˢ (univ : Set (Fin 2 → ℝ))) := by
    apply (hm i j).congr
    intro p hp
    exact congrFun (coe_restartTestSlice
      (contDiff_torusSlice_of_contDiffOn (hm i j) hp.1)) _
  have hcont (i j : Fin (Module.finrank ℝ Y)) :
      ContinuousOn
        (fun p : ℝ × H =>
          inner ℝ (W ω p.1 (restartTestSlice (m i j) p.2)) (b i) • b j)
        (Icc (r : ℝ) (t : ℝ) ×ˢ S) :=
    ((continuousOn_apply_varyingTest_param hW ω (restartTestSlice (m i j))
      hD hS hSD (hφ i j)).inner continuousOn_const).smul continuousOn_const
  refine (continuousOn_finsetSum Finset.univ fun i _ =>
    continuousOn_finsetSum Finset.univ fun j _ => hcont i j).congr ?_
  intro p hp
  let hKs := contDiff_torusSlice_of_contDiffOn hK (hSD hp.2)
  change pairKernel (W ω p.1) (K p.2) =
    ∑ i, ∑ j,
      inner ℝ (W ω p.1 (restartTestSlice (m i j) p.2)) (b i) • b j
  rw [pairKernel_eq_sum_matrixTests _ _ hKs]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have htest : restartTestSlice (m i j) p.2 = pairKernelMatrixTest (K p.2) hKs i j :=
    Subtype.ext (coe_restartTestSlice
      (contDiff_torusSlice_of_contDiffOn (hm i j) (hSD hp.2)))
  rw [htest]

/-- Fixed two-parameter form of the pathwise pairing continuity theorem. -/
theorem IsCylindricalWiener.continuousOn_pairKernel_varying_param
    (hW : IsCylindricalWiener 𝓕 P W) (ω : Ω)
    (K : ℝ × ℝ → Torus2 → Y →L[ℝ] Y) {D : Set (ℝ × ℝ)}
    (hD : UniqueDiffOn ℝ D) {r t : ℝ≥0} {S : Set (ℝ × ℝ)}
    (hS : IsCompact S) (hSD : S ⊆ D)
    (hK : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × (Fin 2 → ℝ) => K p.1 (torusProj p.2)) (D ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × (ℝ × ℝ) => pairKernel (W ω p.1) (K p.2))
      (Icc (r : ℝ) (t : ℝ) ×ˢ S) :=
  hW.continuousOn_pairKernel_varying_general_param ω K hD hS hSD hK

/-- Pairing a path distribution with the zero operator kernel gives zero. -/
theorem pairKernel_zero (u : TestDual Y) :
    pairKernel u (fun _ => (0 : Y →L[ℝ] Y)) = 0 := by
  have hK : ContDiff ℝ (⊤ : ℕ∞)
      ((fun _ : Torus2 => (0 : Y →L[ℝ] Y)) ∘ torusProj) := contDiff_const
  have htest (i j : Fin (Module.finrank ℝ Y)) :
      pairKernelMatrixTest (fun _ => (0 : Y →L[ℝ] Y)) hK i j = 0 := by
    apply Subtype.ext
    funext y
    simp [pairKernelMatrixTest]
  rw [pairKernel_eq_sum_matrixTests _ _ hK]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  rw [htest, map_zero]
  simp

section RestartTriangle

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- On a positive restart window, the actual pathwise `noisePathIntegral`
against the physically regularized heat kernel is jointly continuous in its
cutoff and terminal times. The conclusion includes the diagonal `r = b`. -/
theorem IsCylindricalWiener.continuousOn_noisePathIntegral_regularizedRestart_triangle
    {W₀ : Ω → ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsCylindricalWiener 𝓕 P W₀)
    (ω : Ω)
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (_hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε)
    (x : Torus2) {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀T : r₀ ≤ T) :
    ContinuousOn
      (fun p : ℝ × ℝ =>
        noisePathIntegral (fun s => W₀ ω s)
          (regularizedCovariantHeatKernel q ρ ε p.2 x) p.1 p.2)
      {p : ℝ × ℝ | r₀ ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T} := by
  let D : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Iic T
  let P : Set (ℝ × ℝ) := Icc r₀ T ×ˢ Icc (0 : ℝ) T
  let G (p : ℝ × ℝ) : Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤 :=
    restartZeroExtendedRegularizedKernel q ρ ε p.2 x p.1
  let Gs (p : ℝ × ℝ) : Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤 :=
    torusTimeDeriv (fun s => restartZeroExtendedRegularizedKernel q ρ ε p.2 x s) p.1
  have hD : UniqueDiffOn ℝ D :=
    (isOpen_Ioi.uniqueDiffOn.prod (uniqueDiffOn_Iic T))
  have hP : IsCompact P := isCompact_Icc.prod isCompact_Icc
  have hPD : P ⊆ D := by
    rintro ⟨s, b⟩ ⟨⟨hs₀, hsT⟩, ⟨hb₀, hbT⟩⟩
    exact ⟨lt_of_lt_of_le hr₀ hs₀, hbT⟩
  have hG : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : (ℝ × ℝ) × (Fin 2 → ℝ) => G z.1 (torusProj z.2)) (D ×ˢ univ) := by
    simpa only [G] using
      contDiffOn_restartZeroExtendedRegularizedKernel hq hρ hε x
  have hGs : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : (ℝ × ℝ) × (Fin 2 → ℝ) => Gs z.1 (torusProj z.2)) (D ×ˢ univ) := by
    simpa only [Gs] using
      contDiffOn_torusTimeDeriv_restartZeroExtendedRegularizedKernel hq hρ hε x
  let rr : ℝ≥0 := ⟨r₀, le_of_lt hr₀⟩
  let tt : ℝ≥0 := ⟨T, hT.le⟩
  have hPairG := hW.continuousOn_pairKernel_varying_param (W := W₀) ω
    G (D := D) hD (r := rr) (t := tt) hP hPD hG
  have hPairGs := hW.continuousOn_pairKernel_varying_param (W := W₀) ω
    Gs (D := D) hD (r := rr) (t := tt) hP hPD hGs
  let diag (p : ℝ × ℝ) : ℝ × (ℝ × ℝ) := (p.1, p)
  have hdiag : Continuous diag := continuous_fst.prodMk continuous_id
  let lowerPair (p : ℝ × ℝ) := pairKernel (W₀ ω p.1) (G p)
  let derivPair (p : ℝ × ℝ) := pairKernel (W₀ ω p.1) (Gs p)
  have hLowerPair : ContinuousOn lowerPair P := by
    have h := hPairG.comp hdiag.continuousOn (fun p hp =>
      ⟨(show (diag p).1 ∈ Icc (rr : ℝ) (tt : ℝ) from by
          change r₀ ≤ p.1 ∧ p.1 ≤ T
          exact hp.1), hp⟩)
    exact h
  have hDerivPair : ContinuousOn derivPair P := by
    have h := hPairGs.comp hdiag.continuousOn (fun p hp =>
      ⟨(show (diag p).1 ∈ Icc (rr : ℝ) (tt : ℝ) from by
          change r₀ ≤ p.1 ∧ p.1 ≤ T
          exact hp.1), hp⟩)
    exact h
  let cS (s : ℝ) := max r₀ (min s T)
  let cB (b : ℝ) := max 0 (min b T)
  let clamp (p : ℝ × ℝ) := (cS p.1, cB p.2)
  have hcS : Continuous cS := continuous_const.max (continuous_id.min continuous_const)
  have hcB : Continuous cB := continuous_const.max (continuous_id.min continuous_const)
  have hclamp : Continuous clamp :=
    (hcS.comp continuous_fst).prodMk (hcB.comp continuous_snd)
  have hcS_mem (s : ℝ) : cS s ∈ Icc r₀ T := by
    constructor
    · exact le_max_left _ _
    · exact max_le hr₀T (min_le_right _ _)
  have hcB_mem (b : ℝ) : cB b ∈ Icc (0 : ℝ) T := by
    constructor
    · exact le_max_left _ _
    · exact max_le hT.le (min_le_right _ _)
  have hclamp_mem (p : ℝ × ℝ) : clamp p ∈ P := ⟨hcS_mem _, hcB_mem _⟩
  let dbar (p : ℝ × ℝ) := derivPair (clamp p)
  have hdbar : Continuous dbar := by
    rw [← continuousOn_univ]
    exact hDerivPair.comp hclamp.continuousOn (fun p _ => hclamp_mem p)
  have hcS_id {s : ℝ} (hs : s ∈ Icc r₀ T) : cS s = s := by
    dsimp [cS]
    rw [min_eq_left hs.2, max_eq_right hs.1]
  have hcB_id {b : ℝ} (hb : b ∈ Icc (0 : ℝ) T) : cB b = b := by
    dsimp [cB]
    rw [min_eq_left hb.2, max_eq_right hb.1]
  have hdbar_eq {p : ℝ × ℝ} (hp : p ∈ P) : dbar p = derivPair p := by
    dsimp [dbar, clamp]
    rw [hcS_id hp.1, hcB_id hp.2]
  obtain ⟨M₀, hM₀⟩ := (hP.image_of_continuousOn hDerivPair).isBounded.exists_norm_le
  let M := max M₀ 0
  have hMnonneg : 0 ≤ M := le_max_right _ _
  have hM (p : ℝ × ℝ) (hp : p ∈ P) : ‖derivPair p‖ ≤ M :=
    (hM₀ _ ⟨p, hp, rfl⟩).trans (le_max_left _ _)
  let cutIntegrand (p : ℝ × ℝ) (s : ℝ) :=
    (Iic p.1).indicator (fun u => dbar (u, p.2)) s
  let primitive (p : ℝ × ℝ) := ∫ s in r₀..T, cutIntegrand p s
  have hmeas (p : ℝ × ℝ) :
      AEStronglyMeasurable (cutIntegrand p) (volume.restrict (Ι r₀ T)) := by
    have hc : Continuous (fun s : ℝ => dbar (s, p.2)) :=
      hdbar.comp (continuous_id.prodMk continuous_const)
    change AEStronglyMeasurable ((Iic p.1).indicator (fun s => dbar (s, p.2))) _
    exact hc.aestronglyMeasurable.indicator measurableSet_Iic |>.restrict
  have hbound (p : ℝ × ℝ) :
      ∀ᵐ s ∂volume, s ∈ Ι r₀ T → ‖cutIntegrand p s‖ ≤ M := by
    refine ae_of_all _ fun s hs => ?_
    rw [uIoc_of_le hr₀T] at hs
    by_cases h : s ≤ p.1
    · dsimp only [cutIntegrand]
      rw [indicator_of_mem (show s ∈ Iic p.1 from h)]
      change ‖derivPair (clamp (s, p.2))‖ ≤ M
      exact hM (clamp (s, p.2)) (hclamp_mem (s, p.2))
    · dsimp only [cutIntegrand]
      rw [indicator_of_notMem (show s ∉ Iic p.1 from h), norm_zero]
      exact hMnonneg
  have hcontAtIntegrand (p : ℝ × ℝ) :
      ∀ᵐ s ∂volume, s ∈ Ι r₀ T →
        ContinuousAt (fun p' => cutIntegrand p' s) p := by
    have hne : ∀ᵐ s ∂volume, s ≠ p.1 := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton p.1)] with s hs
      exact hs
    filter_upwards [hne] with s hs _
    by_cases h : s ≤ p.1
    · have hlt : s < p.1 := lt_of_le_of_ne h hs
      have hEq : (fun p' => cutIntegrand p' s) =ᶠ[𝓝 p]
          fun p' => dbar (s, p'.2) := by
        filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hlt]
          with p' hp'
        simp [cutIntegrand, hp'.le]
      have hcoord : ContinuousAt (fun p' : ℝ × ℝ => (s, p'.2)) p :=
        continuous_const.continuousAt.prodMk continuous_snd.continuousAt
      exact (hdbar.continuousAt.comp hcoord).congr_of_eventuallyEq hEq
    · have hlt : p.1 < s := lt_of_not_ge h
      have hEq : (fun p' => cutIntegrand p' s) =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hlt]
          with p' hp'
        simp [cutIntegrand, not_le_of_gt hp']
      exact continuousAt_const.congr_of_eventuallyEq hEq
  have hprimitive : Continuous primitive := by
    rw [continuous_iff_continuousAt]
    intro p
    exact intervalIntegral.continuousAt_of_dominated_interval
      (F := cutIntegrand) (bound := fun _ => M) (μ := volume) (a := r₀) (b := T)
      (Eventually.of_forall hmeas) (Eventually.of_forall hbound)
      intervalIntegrable_const (hcontAtIntegrand p)
  have hprimitive_eq {u b : ℝ} (hu : u ∈ Icc r₀ T)
      (hb : b ∈ Icc (0 : ℝ) T) :
      primitive (u, b) = ∫ s in r₀..u, dbar (s, b) := by
    dsimp [primitive, cutIntegrand]
    change (∫ s in r₀..T,
      ({s : ℝ | s ≤ u}.indicator (fun s => dbar (s, b))) s) = _
    rw [intervalIntegral.integral_indicator hu]
  have hprimitive_difference {r b : ℝ} (hr : r ∈ Icc r₀ T)
      (hb : b ∈ Icc (0 : ℝ) T) (hrb : r ≤ b) :
      (∫ s in r..b, derivPair (s, b)) = primitive (b, b) - primitive (r, b) := by
    have hsection : Continuous (fun s : ℝ => dbar (s, b)) :=
      hdbar.comp (continuous_id.prodMk continuous_const)
    have hInt (u : ℝ) : IntervalIntegrable (fun s : ℝ => dbar (s, b)) volume r₀ u :=
      hsection.intervalIntegrable _ _
    have hSame : EqOn (fun s => derivPair (s, b)) (fun s => dbar (s, b)) [[r, b]] := by
      intro s hs
      have hs' : s ∈ Icc r b := by simpa [uIcc_of_le hrb] using hs
      have hsP : (s, b) ∈ P :=
        ⟨⟨hr.1.trans hs'.1, hs'.2.trans hb.2⟩, hb⟩
      exact (hdbar_eq hsP).symm
    calc
      _ = ∫ s in r..b, dbar (s, b) := intervalIntegral.integral_congr hSame
      _ = (∫ s in r₀..b, dbar (s, b)) - ∫ s in r₀..r, dbar (s, b) :=
        (intervalIntegral.integral_interval_sub_left (hInt b) (hInt r)).symm
      _ = primitive (b, b) - primitive (r, b) := by
        rw [← hprimitive_eq ⟨hr.1.trans hrb, hb.2⟩ hb,
          ← hprimitive_eq hr hb]
  let Q (p : ℝ × ℝ) :=
    -lowerPair p - (primitive (p.2, p.2) - primitive (p.1, p.2))
  have hQ : ContinuousOn Q P := by
    have hbb : Continuous (fun p : ℝ × ℝ => primitive (p.2, p.2)) :=
      hprimitive.comp (continuous_snd.prodMk continuous_snd)
    have hrb : Continuous (fun p : ℝ × ℝ => primitive (p.1, p.2)) :=
      hprimitive.comp (continuous_fst.prodMk continuous_snd)
    exact hLowerPair.neg.sub (hbb.sub hrb).continuousOn
  let A : Set (ℝ × ℝ) := {p | r₀ ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T}
  have hAP : A ⊆ P := by
    rintro ⟨r, b⟩ ⟨hr, hrb, hb⟩
    exact ⟨⟨hr, hrb.trans hb⟩, ⟨(le_of_lt hr₀).trans (hr.trans hrb), hb⟩⟩
  have hEq (p : ℝ × ℝ) (hp : p ∈ A) :
      noisePathIntegral (fun s => W₀ ω s)
        (regularizedCovariantHeatKernel q ρ ε p.2 x) p.1 p.2 = Q p := by
    have hr : p.1 ∈ Icc r₀ T := ⟨hp.1, hp.2.1.trans hp.2.2⟩
    have hb : p.2 ∈ Icc (0 : ℝ) T :=
      ⟨(le_of_lt hr₀).trans (hp.1.trans hp.2.1), hp.2.2⟩
    have hraw := noisePathIntegral_restartZeroExtendedRegularizedKernel
      (fun s => W₀ ω s) q hρ hε hp.2.1 x
    have hKernel : restartZeroExtendedRegularizedKernel q ρ ε p.2 x p.2 =
        (fun _ => (0 : OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)) := by
      funext y
      simp [restartZeroExtendedRegularizedKernel]
    have hEnd : pairKernel (W₀ ω p.2)
        (restartZeroExtendedRegularizedKernel q ρ ε p.2 x p.2) = 0 := by
      rw [hKernel]
      exact pairKernel_zero _
    have hPrim := hprimitive_difference hr hb hp.2.1
    calc
      _ = noisePathIntegral (fun s => W₀ ω s)
          (restartZeroExtendedRegularizedKernel q ρ ε p.2 x)
          p.1 p.2 := hraw.symm
      _ = pairKernel (W₀ ω p.2)
            (restartZeroExtendedRegularizedKernel q ρ ε p.2 x p.2) -
          pairKernel (W₀ ω p.1)
            (restartZeroExtendedRegularizedKernel q ρ ε p.2 x p.1) -
          ∫ s in p.1..p.2,
            pairKernel (W₀ ω s)
              (fun y => deriv
                (fun s' => restartZeroExtendedRegularizedKernel q ρ ε p.2 x s' y) s) := rfl
      _ = Q p := by
        rw [hEnd, zero_sub]
        have hI :
            (∫ s in p.1..p.2,
              pairKernel (W₀ ω s)
                (fun y => deriv (fun s' =>
                  restartZeroExtendedRegularizedKernel q ρ ε p.2 x s' y) s)) =
            (∫ s in p.1..p.2, derivPair (s, p.2)) := by
          rfl
        rw [hI]
        rw [hPrim]
  exact (hQ.mono hAP).congr fun p hp => hEq p hp

end RestartTriangle

end YangMillsGlobal

end
