/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalTimeLocalization

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.ProjIcc
import YangMillsGlobal.Stochastic.CylindricalKernelMeasurability

/-!
# Samplewise time integrals of localized cylindrical noise

Testing the Bochner integral in `L²(P)` against indicators identifies
it with the time integral of any jointly measurable representative.
The version for the actual localized curvature kernel follows by
assembling the finitely many scalar coordinates.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

private theorem integral_norm_le_norm_Lp_two_of_ae_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Ω → ℝ} {f : Lp ℝ 2 P} (h : g =ᵐ[P] f) :
    (∫ ω, ‖g ω‖ ∂P) ≤ ‖f‖ := by
  have hm : MemLp g 2 P := MemLp.ae_eq h.symm (Lp.memLp f)
  have hi := hm.integrable (show (1 : ℝ≥0∞) ≤ 2 by norm_num)
  apply (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).1
  rw [ofReal_integral_eq_lintegral_ofReal hi.norm (ae_of_all _ fun _ => norm_nonneg _)]
  simp_rw [ofReal_norm]
  rw [← eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable,
    Lp.enorm_def, eLpNorm_congr_ae h]
  exact eLpNorm_le_eLpNorm_of_exponent_le (show (1 : ℝ≥0∞) ≤ 2 by norm_num)

/-- An integrable family of `L²(P)` classes with a jointly measurable
representative has an integrable product representative. Its samplewise
time integral agrees almost surely with the Bochner integral in `L²(P)`. -/
theorem integrable_and_ae_integral_eq_integral_Lp_two_of_joint
    {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    {η : Measure A} [SFinite η] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : A → Lp ℝ 2 P} (hf : Integrable f η) {X : A × Ω → ℝ} (hX : Measurable X)
    (h : ∀ᵐ t ∂η, (fun ω => X (t, ω)) =ᵐ[P] f t) :
    Integrable X (η.prod P) ∧
      (fun ω => ∫ t, X (t, ω) ∂η) =ᵐ[P]
        ((∫ t, f t ∂η : Lp ℝ 2 P) : Ω → ℝ) := by
  have hInt : Integrable X (η.prod P) := by
    apply (integrable_prod_iff hX.aestronglyMeasurable).2
    constructor
    · filter_upwards [h] with t ht
      exact (MemLp.ae_eq ht.symm (Lp.memLp (f t))).integrable (by norm_num)
    · have hm : AEStronglyMeasurable (fun t => ∫ ω, ‖X (t, ω)‖ ∂P) η :=
        hX.norm.aestronglyMeasurable.integral_prod_right'
      refine hf.norm.mono' hm ?_
      filter_upwards [h] with t ht
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact integral_norm_le_norm_Lp_two_of_ae_eq ht
  refine ⟨hInt, ?_⟩
  let F : Lp ℝ 2 P := ∫ t, f t ∂η
  have hF : Integrable (F : Ω → ℝ) P := (Lp.memLp F).integrable (by norm_num)
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => hInt.integral_prod_right.integrableOn) (fun _ _ _ => hF.integrableOn)
  intro s hs hμs
  let v : Lp ℝ 2 P := indicatorConstLp 2 hs hμs.ne (1 : ℝ)
  have hSr : Integrable X (η.prod (P.restrict s)) :=
    hInt.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  calc
    _ = ∫ t, ∫ ω in s, X (t, ω) ∂P ∂η :=
      (integral_integral_swap (f := fun t ω => X (t, ω)) hSr).symm
    _ = ∫ t, ∫ ω in s, f t ω ∂P ∂η := by
      apply integral_congr_ae
      filter_upwards [h] with t ht
      exact integral_congr_ae (ht.filter_mono ae_restrict_le)
    _ = ∫ t, inner ℝ v (f t) ∂η :=
      integral_congr_ae (ae_of_all _ fun t => (L2.inner_indicatorConstLp_one hs hμs.ne (f t)).symm)
    _ = inner ℝ v F := integral_inner hf v
    _ = _ := L2.inner_indicatorConstLp_one hs hμs.ne F

section DerivativeLift

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- An ambient `L²` derivative of a curve in the closed cylindrical integrand
space again lies in that closed space. -/
theorem mem_cylindricalIntervalClosure_of_hasDerivAt
    {f : ℝ → cylindricalIntervalClosure Y}
    {G : Lp Y 2 (volume : Measure (ℝ × Torus2))} {t : ℝ}
    (h : HasDerivAt (fun s => (f s : Lp Y 2 (volume : Measure (ℝ × Torus2)))) G t) :
    G ∈ cylindricalIntervalClosure Y := by
  have hc : IsClosed ((cylindricalIntervalClosure Y : Submodule ℝ
      (Lp Y 2 (volume : Measure (ℝ × Torus2)))) : Set (Lp Y 2 (volume : Measure (ℝ × Torus2)))) :=
    (cylindricalIntervalSteps Y).isClosed_topologicalClosure
  refine hc.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.1 h) (Eventually.of_forall fun s => ?_)
  rw [slope_def_module]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (f s).2 (f t).2)

/-- The ambient derivative lifts to the subtype `cylindricalIntervalClosure Y`. -/
theorem hasDerivAt_cylindricalIntervalClosure_of_hasDerivAt
    {f : ℝ → cylindricalIntervalClosure Y}
    {G : Lp Y 2 (volume : Measure (ℝ × Torus2))} {t : ℝ}
    (h : HasDerivAt (fun s => (f s : Lp Y 2 (volume : Measure (ℝ × Torus2)))) G t) :
    HasDerivAt f (⟨G, mem_cylindricalIntervalClosure_of_hasDerivAt h⟩ :
      cylindricalIntervalClosure Y) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine tendsto_subtype_rng.2 ?_
  refine (hasDerivAt_iff_tendsto_slope.1 h).congr fun s => ?_
  simp [slope_def_module]

end DerivativeLift

variable {Y Ω : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : Ω → ℝ → TestDual Y}

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- Composing with the cylindrical Wiener integration: the ambient `L²(P)`
derivative of `s ↦ ∫ f s dW` is the integral of the ambient derivative `G`. -/
theorem IsCylindricalWiener.hasDerivAt_cylindricalIntegration_of_hasDerivAt
    (hW : IsCylindricalWiener 𝓕 P W) {f : ℝ → cylindricalIntervalClosure Y}
    {G : Lp Y 2 (volume : Measure (ℝ × Torus2))} {t : ℝ}
    (h : HasDerivAt (fun s => (f s : Lp Y 2 (volume : Measure (ℝ × Torus2)))) G t) :
    HasDerivAt (fun s => (hW.cylindricalIntegration (f s) : Lp ℝ 2 P))
      (hW.cylindricalIntegration ⟨G, mem_cylindricalIntervalClosure_of_hasDerivAt h⟩ :
        Lp ℝ 2 P) t :=
  hW.cylindricalIntegration.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_cylindricalIntervalClosure_of_hasDerivAt h)

/-- Continuous rows on the physical terminal interval admit one jointly
measurable version. For each fixed time interval its samplewise integral
is the cylindrical integral of the closed rows integrated on that interval. -/
theorem IsCylindricalWiener.exists_measurable_cylindricalVectorIntegral_timeIntegral
    (hW : IsCylindricalWiener 𝓕 P W) {T : ℝ} (hT : 0 ≤ T)
    (F : ℝ → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    (hF : ∀ j, ContinuousOn (fun t => F t j) (Icc (0 : ℝ) T)) :
    ∃ X : ℝ × Ω → Y, Measurable X ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        (fun ω => X (t, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (F t)) ∧
      ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T →
        ∀ᵐ ω ∂P, IntervalIntegrable (fun t => X (t, ω)) volume a b ∧
          (∫ t in a..b, X (t, ω)) =
            hW.cylindricalVectorIntegral (fun j => ∫ t in Ioc a b, F t j) ω := by
  let D := Icc (0 : ℝ) T
  let : CompactSpace D := isCompact_iff_compactSpace.1 isCompact_Icc
  let : MeasurableSpace (cylindricalIntervalClosure Y) := borel _
  let : BorelSpace (cylindricalIntervalClosure Y) := ⟨rfl⟩
  let : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  let : CompleteSpace (cylindricalIntervalClosure Y) :=
    (cylindricalIntervalSteps Y).isClosed_topologicalClosure.completeSpace_coe
  let f (t : D) (j : Fin (Module.finrank ℝ Y)) := F t j
  have hCont (j : Fin (Module.finrank ℝ Y)) : Continuous (fun t => f t j) :=
    continuousOn_iff_continuous_domRestrict.1 (hF j)
  choose J hJ he using (fun j : Fin (Module.finrank ℝ Y) =>
    hW.exists_measurable_cylindricalIntegration_family (fun t => f t j)
      (hCont j).measurable (isCompact_range (hCont j)).isSeparable)
  let c := projIcc (0 : ℝ) T hT
  let Z (j : Fin (Module.finrank ℝ Y)) (p : ℝ × Ω) := J j (c p.1, p.2)
  have hZ (j : Fin (Module.finrank ℝ Y)) : Measurable (Z j) :=
    (hJ j).comp ((continuous_projIcc.measurable.comp measurable_fst).prodMk measurable_snd)
  have hEq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (j : Fin (Module.finrank ℝ Y)) :
      (fun ω => Z j (t, ω)) =ᵐ[P] hW.cylindricalIntegration (F t j) := by
    have hc : (c t : ℝ) = t := by
      change (projIcc (0 : ℝ) T hT t : ℝ) = t
      rw [coe_projIcc, min_eq_right ht.2, max_eq_right ht.1]
    simpa only [Z, f, hc] using he j (c t)
  let e := stdOrthonormalBasis ℝ Y
  let X (p : ℝ × Ω) := ∑ j, Z j p • e j
  have hX : Measurable X :=
    Finset.measurable_sum Finset.univ fun j _ =>
      (continuous_id.smul (continuous_const (y := e j))).measurable.comp (hZ j)
  refine ⟨X, hX, ?_, ?_⟩
  · intro t ht
    filter_upwards [ae_all_iff.2 (hEq t ht)] with ω hω
    exact Finset.sum_congr rfl (fun j _ => congrArg (fun s : ℝ => s • e j) (hω j))
  · intro a b ha hab hb
    let η : Measure ℝ := volume.restrict (Ioc a b)
    have hInterval (j : Fin (Module.finrank ℝ Y)) :
        Integrable (fun t => F t j) η :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
        (((hF j).mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab)
    let I := hW.cylindricalIntegration.toContinuousLinearMap
    have hInt (j : Fin (Module.finrank ℝ Y)) :
        Integrable (fun t => hW.cylindricalIntegration (F t j)) η :=
      I.integrable_comp (hInterval j)
    have hAe (j : Fin (Module.finrank ℝ Y)) :
        ∀ᵐ t ∂η, (fun ω => Z j (t, ω)) =ᵐ[P] hW.cylindricalIntegration (F t j) := by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))]
        with t ht
      exact hEq t ⟨ha.trans ht.1.le, ht.2.trans hb⟩ j
    have hFiber (j : Fin (Module.finrank ℝ Y)) :
        ∀ᵐ ω ∂P, Integrable (fun t => Z j (t, ω)) η ∧
          (∫ t, Z j (t, ω) ∂η) =
            hW.cylindricalIntegration (∫ t, F t j ∂η) ω := by
      obtain ⟨hProd, hIntEq⟩ :=
        integrable_and_ae_integral_eq_integral_Lp_two_of_joint (hInt j) (hZ j) (hAe j)
      have hc : (∫ t, hW.cylindricalIntegration (F t j) ∂η) =
          hW.cylindricalIntegration (∫ t, F t j ∂η) :=
        I.integral_comp_comm (hInterval j)
      filter_upwards [hProd.prod_left_ae, hIntEq] with ω hω hw
      rw [hc] at hw
      exact ⟨hω, hw⟩
    filter_upwards [ae_all_iff.2 hFiber] with ω hω
    have hs (j : Fin (Module.finrank ℝ Y)) : Integrable (fun t => Z j (t, ω) • e j) η :=
      (hω j).1.smul_const _
    have hIntX : Integrable (fun t => X (t, ω)) η :=
      integrable_finsetSum Finset.univ (fun j _ => hs j)
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hIntX, ?_⟩
    rw [intervalIntegral.integral_of_le hab]
    change (∫ t, ∑ j, Z j (t, ω) • e j ∂η) =
      ∑ j, hW.cylindricalIntegration (∫ t, F t j ∂η) ω • e j
    rw [integral_finsetSum _ (fun j _ => hs j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_smul_const, (hω j).2]

section Curvature

variable {n : ℕ} {𝔤 E : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- For the actual `ρ_ε χ_N q` curvature kernel, the samplewise integral of a
jointly measurable version has the localized Gaussian moment gain. The
positive lower-cutoff limit agrees at each fixed terminal time, and
integration agrees with the closed cylindrical integral at each fixed
terminal interval. -/
theorem IsInitialClassFlow.exists_measurable_timeIntegral_lagLocalizedCurvature_le
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
    {w : Ω → ℝ → TestDual (OneFormVal 𝔤)} (hW : IsCylindricalWiener 𝓕 P w)
    {S : YMHSetting n 𝔤 E} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) :
    let G := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
      (∫ r in 0..T, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖))
    ∃ C : ℝ, 0 < C ∧ ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass →
      ContDiff ℝ (⊤ : ℕ∞) χ → (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) →
      Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
      ∀ (ε N : ℝ), 0 < N → ∀ x,
      ∃ (F : ℝ → Fin (Module.finrank ℝ (OneFormVal 𝔤)) →
          cylindricalIntervalClosure (OneFormVal 𝔤)) (X : ℝ × Ω → OneFormVal 𝔤),
        Measurable X ∧
        (∀ t ∈ Icc (0 : ℝ) T, ∀ j,
          (F t j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            cylindricalKernelRowOn (lagLocalizedCovariantHeatKernel q ρ χ ε N t x) j 0 t) ∧
        (∀ t ∈ Icc (0 : ℝ) T,
          (fun ω => X (t, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (F t)) ∧
        (∀ t ∈ Ioc (0 : ℝ) T, ∀ᵐ ω ∂P,
          Tendsto (fun r =>
            noisePathIntegral (w ω) (lagLocalizedCovariantHeatKernel q ρ χ ε N t x) r t)
            (𝓝[>] (0 : ℝ)) (𝓝 (X (t, ω)))) ∧
        ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T →
          let I j := ∫ t in Ioc a b, F t j
          (∀ j, hW.cylindricalIntegration (I j) =
            ∫ t in Ioc a b, hW.cylindricalIntegration (F t j)) ∧
          (∀ᵐ ω ∂P, IntervalIntegrable (fun t => X (t, ω)) volume a b ∧
            (∫ t in a..b, X (t, ω)) = hW.cylindricalVectorIntegral I ω) ∧
          ∀ p : ℝ, 2 ≤ p →
            eLpNorm (fun ω => ∫ t in a..b, X (t, ω)) (ENNReal.ofReal p) P ≤
              ENNReal.ofReal (Real.sqrt ((p + 2) * (Module.finrank ℝ (OneFormVal 𝔤) : ℝ) *
                C * (b - a) * min (b - a) ((N ^ 2)⁻¹)) * G) := by
  intro G
  obtain ⟨C, hC, hGain⟩ :=
    hI.exists_continuous_timeIntegral_lagLocalizedCurvature_le hW hκ hT hq
  obtain ⟨_, _, hMoment⟩ := hI.exists_eLpNorm_lagLocalizedCurvature_le hW hκ hT hq
  refine ⟨C, hC, ?_⟩
  intro ρ χ hρ hχsmooth hχ hSupp ε N hN x
  obtain ⟨F, hCont, hRows, hEstimate⟩ := hGain hρ hχsmooth hχ hSupp ε N hN x
  obtain ⟨X, hX, hFixed, hInt⟩ :=
    hW.exists_measurable_cylindricalVectorIntegral_timeIntegral hI.1.1.le F hCont
  refine ⟨F, X, hX, hRows, hFixed, ?_, ?_⟩
  · intro t ht
    have ht' : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
    obtain ⟨F', hF', hLim, _⟩ := hMoment hρ hχsmooth hχ hSupp ε N hN t ht' x
    have hEq : F' = F t := by
      funext j
      exact Subtype.ext (Lp.ext ((hF' j).trans (hRows t ht' j).symm))
    filter_upwards [hLim ht.1, hFixed t ht'] with ω hω hw
    rw [hw, ← hEq]
    exact hω
  · intro a b ha hab hb
    obtain ⟨hComm, hBound⟩ := hEstimate ha hab hb
    have hEq := hInt ha hab hb
    refine ⟨hComm, hEq, fun p hp => ?_⟩
    rw [eLpNorm_congr_ae (hEq.mono fun _ hw => hw.2)]
    exact hBound p hp

end Curvature

end YangMillsGlobal
