/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
import Mathlib.Topology.Order.ProjIcc

/-! # Terminal-time rows of the actual covariant noise-space band -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- At fixed terminal position the actual heat-band rows can be chosen continuously
in terminal time, with the same curvature-weighted squared norm bound. -/
theorem exists_continuous_closedRows_lagLocalizedYKernel :
    ∃ C : ℝ, 0 < C ∧
      ∀ {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
        {B : ℝ → Torus2 → OneFormVal 𝔤}, IsInitialClassFlow S κ T A₀ B →
        κ < 1 → T ≤ 1 →
        ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
          IsCovHeatKernelCurv S S.bracket T B q →
        ∀ {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
          IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
        let G := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
          (∫ r in 0..T, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖))
        ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass → ContDiff ℝ (⊤ : ℕ∞) χ →
          (∀ τ ≥ 0, χ τ ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
          ∀ {ε N : ℝ}, 0 < ε → 0 < N → ∀ x,
          ∃ F : ℝ → Fin (Module.finrank ℝ (NoiseSpace 𝔤 V)) →
              cylindricalIntervalClosure (NoiseSpace 𝔤 V),
            (∀ j, ContinuousOn (fun t => F t j) (Icc (0 : ℝ) T)) ∧
            ∀ t ∈ Icc (0 : ℝ) T, ∀ j,
              ((F t j : Lp (NoiseSpace 𝔤 V) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
                cylindricalKernelRowOn
                  (lagLocalizedCovariantHeatKernel (yKernel q p) ρ χ ε N t x) j 0 t) ∧
              ‖F t j‖ ^ 2 ≤ C * G ^ 2 := by
  classical
  obtain ⟨C, hC, hRows⟩ := exists_closedRows_lagLocalizedYKernel (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨C, hC, ?_⟩
  intro S κ T A₀ B hI hκ hT q hq p hp G ρ χ hρ hχsmooth hχ hSupp ε N hε hN x
  let Y := NoiseSpace 𝔤 V
  let D := Icc (0 : ℝ) T
  let J (t : D) := lagLocalizedCovariantHeatKernel (yKernel q p) ρ χ ε N t x
  obtain ⟨M, hM⟩ := exists_norm_lagLocalizedYKernel_le hI hκ hT hq hp hρ hχ hSupp ε N
  have hrow (t : D) : ∃ F : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y,
      (∀ j, (F j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (J t) j 0 t) ∧ ∀ j, ‖F j‖ ^ 2 ≤ C * G ^ 2 :=
    hRows hI hκ hT hq hp hρ hχsmooth.continuous.measurable hχ hSupp hε hN t t.2.2 x
  choose F hF hnorm using hrow
  have hCont (j : Fin (Module.finrank ℝ Y)) : Continuous (fun t => F t j) :=
    continuous_closedRows_of_dominated_lagLocalized (K := J) (fun t => F t j) (fun t => hF t j)
      M (fun t s hs y => hM t t.2 s hs x y)
      (continuous_terminal_lagLocalizedKernelRow_of_contDiffOn
        (contDiffOn_lift_yKernel hq hp) hρ hχsmooth hSupp ε hN x j)
  let c := projIcc (0 : ℝ) T hI.1.1.le
  refine ⟨fun t j => F (c t) j, fun j => ((hCont j).comp continuous_projIcc).continuousOn, ?_⟩
  intro t ht j
  have hc : c t = (⟨t, ht⟩ : D) := by
    apply Subtype.ext
    change (projIcc (0 : ℝ) T hI.1.1.le t : ℝ) = t
    rw [coe_projIcc, min_eq_right ht.2, max_eq_right ht.1]
  dsimp only
  rw [hc]
  exact ⟨hF ⟨t, ht⟩ j, hnorm ⟨t, ht⟩ j⟩

/-- For the undifferentiated covariant noise-space heat band (TeX L10786–10806),
a jointly measurable version at fixed terminal position has the Gaussian
time-integration gain. Its fixed-time sections agree with the pathwise limit,
and each fixed samplewise time integral agrees with the integrated closed rows. -/
theorem IsCylindricalWiener.exists_measurable_timeIntegral_lagLocalizedYKernel_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
        [IsProbabilityMeasure P] [MeasurableSpace (NoiseSpace 𝔤 V)] [BorelSpace (NoiseSpace 𝔤 V)]
        {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)} (hW : IsCylindricalWiener 𝓕 P W)
        {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
        {B : ℝ → Torus2 → OneFormVal 𝔤}, IsInitialClassFlow S κ T A₀ B →
        κ < 1 → T ≤ 1 →
        ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
          IsCovHeatKernelCurv S S.bracket T B q →
        ∀ {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
          IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
        let Y := NoiseSpace 𝔤 V
        let G := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
          (∫ r in 0..T, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖))
        ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass → ContDiff ℝ (⊤ : ℕ∞) χ →
          (∀ τ ≥ 0, χ τ ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
          ∀ {ε N : ℝ}, 0 < ε → 0 < N → ∀ x,
          ∃ (F : ℝ → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y) (X : ℝ × Ω → Y),
            Measurable X ∧
            (∀ t ∈ Icc (0 : ℝ) T, ∀ j,
              (F t j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
                cylindricalKernelRowOn
                  (lagLocalizedCovariantHeatKernel (yKernel q p) ρ χ ε N t x) j 0 t) ∧
            (∀ t ∈ Icc (0 : ℝ) T,
              (fun ω => X (t, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (F t)) ∧
            (∀ t ∈ Ioc (0 : ℝ) T, ∀ᵐ ω ∂P,
              Tendsto (fun r => noisePathIntegral (W ω)
                (lagLocalizedCovariantHeatKernel (yKernel q p) ρ χ ε N t x) r t)
                (𝓝[>] (0 : ℝ)) (𝓝 (X (t, ω)))) ∧
            ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T →
              let I j := ∫ t in Ioc a b, F t j
              (∀ᵐ ω ∂P, IntervalIntegrable (fun t => X (t, ω)) volume a b ∧
                (∫ t in a..b, X (t, ω)) = hW.cylindricalVectorIntegral I ω) ∧
              ∀ r : ℝ, 2 ≤ r →
                eLpNorm (fun ω => ∫ t in a..b, X (t, ω)) (ENNReal.ofReal r) P ≤
                  ENNReal.ofReal (Real.sqrt ((r + 2) * (Module.finrank ℝ Y : ℝ) *
                    C * (b - a) * min (b - a) ((N ^ 2)⁻¹)) * G) := by
  obtain ⟨C, hC, hRows⟩ :=
    exists_continuous_closedRows_lagLocalizedYKernel (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨32 * C, by positivity, ?_⟩
  intro Ω mΩ 𝓕 P hP mY bY W hW S κ T A₀ B hI hκ hT q hq p hp Y G
    ρ χ hρ hχsmooth hχ hSupp ε N hε hN x
  let : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  let : CompleteSpace (cylindricalIntervalClosure Y) :=
    (cylindricalIntervalSteps Y).isClosed_topologicalClosure.completeSpace_coe
  obtain ⟨F, hCont, hRows⟩ := hRows hI hκ hT hq hp hρ hχsmooth hχ hSupp hε hN x
  obtain ⟨X, hX, hFixed, hIntegral⟩ :=
    hW.exists_measurable_cylindricalVectorIntegral_timeIntegral hI.1.1.le F hCont
  refine ⟨F, X, hX, fun t ht j => (hRows t ht j).1, hFixed, ?_, ?_⟩
  · intro t ht
    have ht' : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
    filter_upwards [hW.ae_tendsto_noisePathIntegral_lagLocalizedYKernel
      hI hκ hT hq hp hρ hχsmooth hχ hSupp ε hN ht.1 ht.2 x (F t)
      (fun j => (hRows t ht' j).1), hFixed t ht'] with ω hlim hω
    simpa only [hω] using hlim
  · intro a b ha hab hb I
    have hInterval : Ioc a b ⊆ Icc (0 : ℝ) T :=
      fun _ ht => ⟨ha.trans ht.1.le, ht.2.trans hb⟩
    have hL : 0 ≤ b - a := sub_nonneg.2 hab
    let R := 16 * (N ^ 2)⁻¹
    let L := min (b - a) ((N ^ 2)⁻¹)
    have hBand : min (b - a) (2 * R) ≤ 32 * L := by
      dsimp only [R, L]
      rw [mul_min_of_nonneg _ _ (by norm_num : 0 ≤ (32 : ℝ))]
      refine le_min ((min_le_left _ _).trans (le_mul_of_one_le_left hL (by norm_num))) ?_
      exact (min_le_right _ _).trans_eq (by ring)
    have hSq (j : Fin (Module.finrank ℝ Y)) :
        ‖I j‖ ^ 2 ≤ (b - a) * (32 * L) * (C * G ^ 2) := by
      have hInt := ((hCont j).integrableOn_compact (μ := volume) isCompact_Icc).mono_set hInterval
      refine (norm_setIntegral_Ioc_sq_le_of_inner_eq_zero hab (R := R) (by positivity)
        (by positivity) hInt (fun t ht => (hRows t (hInterval ht) j).2) ?_).trans ?_
      · intro s hs t ht hgap
        exact inner_eq_zero_of_lagLocalizedCovariantHeatKernel_rows (yKernel q p) hSupp ρ ε hN x
          (hRows s (hInterval hs) j).1 (hRows t (hInterval ht) j).1 hgap
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBand hL) (by positivity)
    have hEq := hIntegral ha hab hb
    refine ⟨hEq, fun r hr => ?_⟩
    rw [eLpNorm_congr_ae (hEq.mono fun _ hω => hω.2)]
    refine (hW.eLpNorm_cylindricalVectorIntegral_le_of_cutoffRows I hr hSq).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hG : 0 ≤ G := Real.exp_nonneg _
    have hNonneg : 0 ≤ (r + 2) * (Module.finrank ℝ Y : ℝ) * (32 * C) * (b - a) * L := by
      have hr' : 0 ≤ r + 2 := by linarith
      have hL' : 0 ≤ L := le_min hL (by positivity)
      positivity
    rw [show (r + 2) * (Module.finrank ℝ Y : ℝ) * ((b - a) * (32 * L) * (C * G ^ 2)) =
      ((r + 2) * (Module.finrank ℝ Y : ℝ) * (32 * C) * (b - a) * L) * G ^ 2 by ring,
      Real.sqrt_mul hNonneg, Real.sqrt_sq hG]

end YangMillsGlobal
