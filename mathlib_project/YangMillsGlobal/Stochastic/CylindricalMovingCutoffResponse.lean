/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Initial.IsInitialClassFlow
public import YangMillsGlobal.Frozen.Renorm.MollifierClass
public import YangMillsGlobal.Frozen.Renorm.RhoEps
public import YangMillsGlobal.Stochastic.CylindricalIntegration
public import YangMillsGlobal.Stochastic.CylindricalKernelLimit
public import YangMillsGlobal.Stochastic.CylindricalCutoffResponse

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.Basic
import YangMillsGlobal.Heat.CurvatureKernelBounds
import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Heat.KernelRowBounds
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
import YangMillsGlobal.Stochastic.CylindricalKernelCovariance
import YangMillsGlobal.Stochastic.CylindricalKernelInitialRegulator
import YangMillsGlobal.Stochastic.CylindricalKernelMovingTerminalTorus
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Moving-terminal continuity of the actual cutoff curvature response rows

At a fixed positive cutoff, the rows of `r, y ↦ rhoEps ρ ε (t - r) • q r y t x` on the
moving window `(0, t]` have cylindrical-closure representatives that are jointly
continuous in the terminal pair `(t, x) ∈ [0, t₁] × 𝕋²`. The moving support is handled
by extending the kernel by zero past the terminal time, inside the fixed window `(0, t₁]`.

On a slab bounded away from terminal time zero, the response has a version continuous
in time and position and jointly measurable with the randomness. At each point it is
almost surely the lower-cutoff limit of the frozen pathwise integral.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal

section MovingCutoffResponse

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

noncomputable local instance movingResponseOperatorGroup : NormedAddCommGroup (Y →L[ℝ] Y) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance movingResponseOperatorSpace : NormedSpace ℝ (Y →L[ℝ] Y) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

/-- The response cutoff at terminal pair `(b, x)`, extended by zero for source times
at or beyond `b`. -/
private noncomputable def movingCutoffResponseKernel
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (ρ : ℝ → ℝ) (ε b : ℝ)
    (x : Torus2) (r : ℝ) (y : Torus2) : Y →L[ℝ] Y :=
  if r < b then rhoEps ρ ε (b - r) • K r y b x else 0

omit [FiniteDimensional ℝ Y] in
private theorem movingCutoffResponseKernel_eq_on_window
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε r b : ℝ} (hε : 0 < ε)
    (hr : r ∈ Ioc (0 : ℝ) b) (x y : Torus2) :
    movingCutoffResponseKernel K ρ ε b x r y = rhoEps ρ ε (b - r) • K r y b x := by
  by_cases h : r < b
  · exact ite_eq_left h
  · have he : r = b := le_antisymm hr.2 (le_of_not_gt h)
    unfold movingCutoffResponseKernel
    rw [ite_eq_right h, he, sub_self,
      rhoEps_eq_zero_of_mem_Icc_lag hρ hε ⟨le_rfl, sq_nonneg ε⟩, zero_smul]

/-- The fixed-window row of the extended kernel is the actual moving-window row,
pointwise. -/
private theorem cylindricalKernelRowOn_movingCutoffResponseKernel
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε)
    {b t₁ : ℝ} (hb : b ≤ t₁) (x : Torus2) (j : Fin (Module.finrank ℝ Y))
    (z : ℝ × Torus2) :
    cylindricalKernelRowOn (movingCutoffResponseKernel K ρ ε b x) j 0 t₁ z =
      cylindricalKernelRowOn (fun r y => rhoEps ρ ε (b - r) • K r y b x) j 0 b z := by
  by_cases hz : z.1 ∈ Ioc (0 : ℝ) b
  · have hJ : movingCutoffResponseKernel K ρ ε b x z.1 z.2 =
        rhoEps ρ ε (b - z.1) • K z.1 z.2 b x :=
      movingCutoffResponseKernel_eq_on_window K hρ hε hz x z.2
    simp only [cylindricalKernelRowOn,
      indicator_of_mem (show z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) t₁ from ⟨hz.1, hz.2.trans hb⟩),
      indicator_of_mem (show z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) b from hz),
      cylindricalKernelRow_eq_adjoint, hJ]
  · have hR : cylindricalKernelRowOn (fun r y => rhoEps ρ ε (b - r) • K r y b x) j 0 b z = 0 :=
      indicator_of_notMem (show z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) b from hz) _
    rw [hR]
    by_cases hz' : z.1 ∈ Ioc (0 : ℝ) t₁
    · have hlt : ¬ z.1 < b := fun h => hz ⟨hz'.1, h.le⟩
      have hJ : movingCutoffResponseKernel K ρ ε b x z.1 z.2 = 0 := ite_eq_right hlt
      simp only [cylindricalKernelRowOn,
        indicator_of_mem (show z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) t₁ from hz'),
        cylindricalKernelRow_eq_adjoint, hJ, map_zero, zero_apply]
    · exact indicator_of_notMem (show z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) t₁ from hz') _

/-- At a fixed positive source time, the extended kernel is jointly continuous in the
terminal pair: smooth where `r < b`, and zero on the zero-lag strip `b < r + ε²`. -/
private theorem continuous_movingCutoffResponseKernel_apply
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsFundamentalSolOn L T K)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε) {t₁ : ℝ} (ht₁ : t₁ ≤ T)
    {r : ℝ} (hr : 0 < r) (y : Torus2) :
    Continuous (fun p : Icc (0 : ℝ) t₁ × Torus2 =>
      movingCutoffResponseKernel K ρ ε (p.1 : ℝ) p.2 r y) := by
  obtain ⟨η, rfl⟩ := torusProj_surjective y
  let X := Fin 2 → ℝ
  let π : Icc (0 : ℝ) t₁ × X → Icc (0 : ℝ) t₁ × Torus2 := Prod.map id torusProj
  have hπ : IsOpenQuotientMap π := IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap
  let f (w : Icc (0 : ℝ) t₁ × X) : Y →L[ℝ] Y :=
    movingCutoffResponseKernel K ρ ε (w.1 : ℝ) (torusProj w.2) r (torusProj η)
  have hTime : Continuous (fun w : Icc (0 : ℝ) t₁ × X => (w.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  let A : Set (Icc (0 : ℝ) t₁ × X) := (fun w => (w.1 : ℝ)) ⁻¹' Ioi r
  let B : Set (Icc (0 : ℝ) t₁ × X) := (fun w => (w.1 : ℝ)) ⁻¹' Iio (r + ε ^ 2)
  have hOpenA : IsOpen A := isOpen_Ioi.preimage hTime
  have hOpenB : IsOpen B := isOpen_Iio.preimage hTime
  let g (w : Icc (0 : ℝ) t₁ × X) : ℝ × X × ℝ × X := (r, η, (w.1 : ℝ), w.2)
  have hg : Continuous g :=
    continuous_const.prodMk (continuous_const.prodMk (hTime.prodMk continuous_snd))
  have hRaw := hK.1.continuousOn.comp (s := A) hg.continuousOn
    (fun w (hw : r < (w.1 : ℝ)) => ⟨hr, hw, w.1.2.2.trans ht₁⟩)
  have hρc : ContDiff ℝ (⊤ : ℕ∞) (rhoEps ρ ε) := hρ.1.comp (contDiff_const.mul contDiff_id)
  have hρt : Continuous (fun w : Icc (0 : ℝ) t₁ × X => rhoEps ρ ε ((w.1 : ℝ) - r)) :=
    hρc.continuous.comp (hTime.sub continuous_const)
  have hA : ContinuousOn f A :=
    (hρt.continuousOn.smul hRaw).congr fun w (hw : r < (w.1 : ℝ)) => ite_eq_left hw
  have hB : ContinuousOn f B := by
    have hZero : ContinuousOn (fun _ : Icc (0 : ℝ) t₁ × X => (0 : Y →L[ℝ] Y)) B :=
      continuousOn_const
    refine hZero.congr fun w hw => ?_
    have hw' : (w.1 : ℝ) < r + ε ^ 2 := hw
    change (if r < (w.1 : ℝ) then rhoEps ρ ε ((w.1 : ℝ) - r) •
      K r (torusProj η) (w.1 : ℝ) (torusProj w.2) else 0) = 0
    by_cases h : r < (w.1 : ℝ)
    · rw [ite_eq_left h, rhoEps_eq_zero_of_mem_Icc_lag hρ hε ⟨sub_nonneg.2 h.le, by linarith⟩,
        zero_smul]
    · exact ite_eq_right h
  have hf : Continuous f := by
    refine continuousOn_univ.1 ((hA.union_of_isOpen hB hOpenA hOpenB).mono fun w _ => ?_)
    by_cases h : r < (w.1 : ℝ)
    · exact Or.inl h
    · have hε2 := sq_pos_of_pos hε
      have h' : (w.1 : ℝ) ≤ r := le_of_not_gt h
      exact Or.inr (show (w.1 : ℝ) < r + ε ^ 2 by linarith)
  apply hπ.continuous_comp_iff.mp
  exact hf

private theorem continuous_movingCutoffResponse_row
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsFundamentalSolOn L T K)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε) {t₁ : ℝ} (ht₁ : t₁ ≤ T)
    (j : Fin (Module.finrank ℝ Y)) (z : ℝ × Torus2) :
    Continuous (fun p : Icc (0 : ℝ) t₁ × Torus2 =>
      cylindricalKernelRowOn (movingCutoffResponseKernel K ρ ε (p.1 : ℝ) p.2) j 0 t₁ z) := by
  by_cases hz : z.1 ∈ Ioc (0 : ℝ) t₁
  · simp only [cylindricalKernelRowOn, indicator_of_mem
      (show z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) t₁ from hz), cylindricalKernelRow_eq_adjoint]
    exact ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Y) (F := Y)).continuous.comp
      (continuous_movingCutoffResponseKernel_apply hK hρ hε ht₁ hz.1 z.2)).clm_apply
      continuous_const
  · simp only [cylindricalKernelRowOn, indicator_of_notMem
      (show z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) t₁ from hz)]
    exact continuous_const

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

noncomputable local instance movingResponseOneFormOperatorGroup :
    NormedAddCommGroup (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance movingResponseOneFormOperatorSpace :
    NormedSpace ℝ (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

/-- One bound for the extended response kernel, uniform in terminal times `b ∈ [0, t₁]`. -/
private theorem IsInitialClassFlow.exists_norm_movingCutoffResponseKernel_le
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) {t₁ : ℝ} (ht₁ : t₁ ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ≥0, ∀ b ∈ Icc (0 : ℝ) t₁, ∀ x : Torus2, ∀ s ∈ Ioc (0 : ℝ) t₁, ∀ y : Torus2,
      ‖movingCutoffResponseKernel q ρ ε b x s y‖ ≤ (M : ℝ) := by
  obtain ⟨C, _, hC⟩ := hI.exists_integral_curvatureSup_le hκ
  have hα : 0 < 1 - (1 + κ) / 2 := by linarith
  obtain ⟨G, hG⟩ : ∃ G : ℝ≥0, ∀ s b : ℝ, 0 < s → s < b → b ≤ t₁ →
      Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
        (∫ u in s..b, ⨆ z : Torus2, ‖curvature S (B u) z 0 1‖)) ≤ (G : ℝ) := by
    refine ⟨⟨Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
      ((C : ℝ) * t₁ ^ (1 - (1 + κ) / 2) / (1 - (1 + κ) / 2))), Real.exp_nonneg _⟩,
      fun s b hs hsb hbt => ?_⟩
    have hpow : b ^ (1 - (1 + κ) / 2) ≤ t₁ ^ (1 - (1 + κ) / 2) :=
      Real.rpow_le_rpow (hs.le.trans hsb.le) hbt hα.le
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      ((hC s b hs.le hsb.le (hbt.trans ht₁)).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow C.coe_nonneg) hα.le))
      (by positivity))
  obtain ⟨D, hD⟩ := exists_bound_torusHeatKernel_positive_lag (b := t₁) (sq_pos_of_pos hε)
  refine ⟨G * D, fun b hb x s hs y => ?_⟩
  by_cases hsb : s < b
  · rw [show movingCutoffResponseKernel q ρ ε b x s y = rhoEps ρ ε (b - s) • q s y b x from
      ite_eq_left hsb]
    by_cases hsmall : b - s ≤ ε ^ 2
    · rw [rhoEps_eq_zero_of_mem_Icc_lag hρ hε ⟨(sub_pos.2 hsb).le, hsmall⟩, zero_smul,
        norm_zero]
      exact NNReal.coe_nonneg _
    · have hlarge : ε ^ 2 < b - s := lt_of_not_ge hsmall
      have hpos : 0 < b - s := (sq_pos_of_pos hε).trans hlarge
      have hρmem : rhoEps ρ ε (b - s) ∈ Icc (0 : ℝ) 1 :=
        hρ.2.1 _ (mul_nonneg (zpow_nonneg hε.le _) hpos.le)
      have hp := (torusHeatKernel_pos hpos (x - y)).le
      have hkernel := hD (b - s) ⟨hlarge.le, by linarith [hs.1, hb.2]⟩ (x - y)
      rw [Real.norm_of_nonneg hp] at hkernel
      have hQ : ‖q s y b x‖ ≤ (G : ℝ) * (D : ℝ) :=
        ((Proofs.norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel S hI.1.2.1 hq hs.1 hsb
            (hb.2.trans ht₁) y x).trans
          (mul_le_mul_of_nonneg_right (hG s b hs.1 hsb hb.2) hp)).trans
          (mul_le_mul_of_nonneg_left hkernel G.coe_nonneg)
      rw [norm_smul, NNReal.coe_mul, Real.norm_of_nonneg hρmem.1]
      exact (mul_le_mul hρmem.2 hQ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · rw [show movingCutoffResponseKernel q ρ ε b x s y = 0 from ite_eq_right hsb, norm_zero]
    exact NNReal.coe_nonneg _

/-- At fixed `ε > 0`, every standard-basis row of the actual cutoff curvature response
`r, y ↦ rhoEps ρ ε (t - r) • q r y t x` on its moving window `(0, t]` has a
cylindrical-closure representative depending continuously on the terminal pair
`(t, x) ∈ [0, t₁] × 𝕋²`. At `t = 0` the window is empty and the row is zero. -/
theorem IsInitialClassFlow.exists_continuous_cutoffCurvatureResponse_closedSlab
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) {t₁ : ℝ} (ht₁ : t₁ ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Icc (0 : ℝ) t₁ × Torus2 → Fin (Module.finrank ℝ (OneFormVal 𝔤)) →
        cylindricalIntervalClosure (OneFormVal 𝔤),
      (∀ j, Continuous (fun p => F p j)) ∧
      ∀ p j, (F p j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (fun r y => rhoEps ρ ε ((p.1 : ℝ) - r) • q r y p.1 p.2)
          j 0 p.1 := by
  obtain ⟨M, hM⟩ := hI.exists_norm_movingCutoffResponseKernel_le hκ ht₁ hq hρ hε
  have hRows (p : Icc (0 : ℝ) t₁ × Torus2) (j : Fin (Module.finrank ℝ (OneFormVal 𝔤))) :
      ∃ G : cylindricalIntervalClosure (OneFormVal 𝔤),
        (G : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn (fun r y => rhoEps ρ ε ((p.1 : ℝ) - r) • q r y p.1 p.2)
            j 0 p.1 := by
    rcases p.1.2.1.eq_or_lt with h0 | hpos
    · refine ⟨0, (Lp.coeFn_zero (E := OneFormVal 𝔤) (p := 2)
        (μ := (volume : Measure (ℝ × Torus2)))).trans (Eventually.of_forall fun z => ?_)⟩
      have hz : z ∉ (Prod.fst ⁻¹' Ioc (0 : ℝ) (p.1 : ℝ) : Set (ℝ × Torus2)) := fun hz' => by
        have h1 : 0 < z.1 := hz'.1
        have h2 : z.1 ≤ (p.1 : ℝ) := hz'.2
        linarith
      exact (indicator_of_notMem hz _).symm
    · let b : ℝ≥0 := ⟨p.1, p.1.2.1⟩
      have hb : 0 < b := by
        rw [← NNReal.coe_pos]
        exact hpos
      obtain ⟨F, -, hF⟩ := hI.exists_continuous_cutoffCurvatureResponse_initialInputs hκ hb
        (p.1.2.2.trans ht₁) hq hρ hε
      exact ⟨F p.2 j, hF p.2 j⟩
  choose F hF using hRows
  refine ⟨F, fun j => ?_, hF⟩
  have hFixed (p : Icc (0 : ℝ) t₁ × Torus2) :
      (F p j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (movingCutoffResponseKernel q ρ ε (p.1 : ℝ) p.2) j 0 t₁ :=
    (hF p j).trans (Eventually.of_forall fun z =>
      (cylindricalKernelRowOn_movingCutoffResponseKernel q hρ hε p.1.2.2 p.2 j z).symm)
  exact continuous_fixedWindow_closedRows
    (K := fun p : Icc (0 : ℝ) t₁ × Torus2 => movingCutoffResponseKernel q ρ ε (p.1 : ℝ) p.2)
    (fun p => F p j) hFixed M (fun p s hs y => hM p.1 p.1.2 p.2 s hs y)
    (continuous_movingCutoffResponse_row hq hρ hε ht₁ j)

/-- A smooth lag weight that vanishes near zero gives a continuous response on
a positive terminal slab from the actual cylindrical rows and their pointwise
path-integral identification. -/
theorem IsInitialClassFlow.exists_sampleContinuous_slab_weightedCurvatureResponse_of_rows
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B) (hκ : κ < 1)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbT : b ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {w : ℝ → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) {ε : ℝ} (hε : 0 < ε)
    (hw0 : ∀ s ∈ Icc (0 : ℝ) (ε ^ 2), w s = 0) (hW : IsCylindricalWiener 𝓕 P W)
    (hRows : ∀ (t : Ioc (0 : ℝ) T) (x : Torus2),
      ∃ F : Fin (Module.finrank ℝ (OneFormVal 𝔤)) → cylindricalIntervalClosure (OneFormVal 𝔤),
        (∀ j, (F j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn (fun s y => w ((t : ℝ) - s) • q s y t x) j 0 t) ∧
        ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω)
          (fun s y => w ((t : ℝ) - s) • q s y t x) r t)
          (𝓝[>] (0 : ℝ)) (𝓝 (hW.cylindricalVectorIntegral F ω))) :
    ∃ U : (Icc a b × Torus2) × Ω → OneFormVal 𝔤, Measurable U ∧
      (∀ ω, Continuous fun p => U (p, ω)) ∧
      ∀ p : Icc a b × Torus2, ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω)
        (fun s y => w ((p.1 : ℝ) - s) • q s y p.1 p.2) r p.1)
        (𝓝[>] (0 : ℝ)) (𝓝 (U (p, ω))) := by
  let bb (θ : Fin 3 → unitInterval) : Ioc (0 : ℝ) T :=
    ⟨boxTerminalTime a b θ, ha.trans_le (boxTerminalTime_mem_Icc hab θ).1,
      (boxTerminalTime_mem_Icc hab θ).2.trans hbT⟩
  have hbb : LipschitzWith (b - a).toNNReal bb :=
    LipschitzWith.of_dist_le_mul fun θ θ' => (lipschitzWith_boxTerminalTime hab).dist_le_mul θ θ'
  have hFace : ∀ θ : Fin 3 → unitInterval,
      ∃ G : Fin (Module.finrank ℝ (OneFormVal 𝔤)) → cylindricalIntervalClosure (OneFormVal 𝔤),
        (∀ j, (G j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn
            (fun r y => w ((bb θ : ℝ) - r) • q r y (bb θ) (torusProj (boxCellPoint θ)))
            j 0 (bb θ)) ∧
        ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω)
          (fun s y => w ((bb θ : ℝ) - s) • q s y (bb θ) (torusProj (boxCellPoint θ)))
            r (bb θ))
          (𝓝[>] (0 : ℝ)) (𝓝 (hW.cylindricalVectorIntegral G ω)) :=
    fun θ => hRows (bb θ) (torusProj (boxCellPoint θ))
  -- spatial mass of the incoming curvature kernel before the intermediate time `ε²/4`
  have hDom : ε ^ 2 ≤ T → ∃ G : ℝ≥0, ∀ r, 0 < r → r < ε ^ 2 / 4 → ∀ y z,
      ‖q r y (ε ^ 2 / 4) z‖ ≤ (G : ℝ) * torusHeatKernel (ε ^ 2 / 4 - r) (z - y) := by
    intro hεT
    let m := ε ^ 2 / 4
    have hmT : m ≤ T := (by dsimp only [m]; nlinarith [sq_nonneg ε] : m ≤ ε ^ 2).trans hεT
    obtain ⟨C, _, hC⟩ := hI.exists_integral_curvatureSup_le hκ
    let M := (C : ℝ) * m ^ (1 - (1 + κ) / 2) / (1 - (1 + κ) / 2)
    let G := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ * M)
    refine ⟨⟨G, Real.exp_nonneg _⟩, fun r hr hrm y z => ?_⟩
    have hg : Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
        (∫ s in r..m, ⨆ x : Torus2, ‖curvature S (B s) x 0 1‖)) ≤ G :=
      Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left (hC r m hr.le hrm.le hmT) (by positivity))
    exact (Proofs.norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel S
      hI.1.2.1 hq hr hrm hmT y z).trans
        (mul_le_mul_of_nonneg_right hg (torusHeatKernel_pos (sub_pos.2 hrm) _).le)
  -- continuous version on the box: composition through `ε²/4` near the singular source
  -- time, smoothness and the zero strip of the lag weight at positive source times
  obtain ⟨V₀, hV₀, hcont₀, hlim₀⟩ :=
    hW.exists_continuous_unitBox_weightedInitialNoise_of_split 3 hq hw hε hw0 bb boxCellPoint
      boxCellPoint_mem_cell (b - a).toNNReal (2 * Real.pi).toNNReal hbb lipschitzWith_boxCellPoint
      (fun r hr hrm y t z hmt htT =>
        Proofs.isCovHeatKernelCurv_bracket_comp S hI.1.2.1 hq hr hrm hmt htT y z)
      hDom hFace
  let Φ : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤 :=
    fun t z s y => w (t - s) • q s y t z
  obtain ⟨U₀, hU₀, hUcont, hUlim, -⟩ :=
    exists_continuous_slab_noisePathIntegral_of_unitBox (P := P) (W := W)
      hab (Φ := Φ) hV₀ hcont₀ hlim₀
  exact ⟨U₀, hU₀, hUcont, hUlim⟩

/-- With the cutoff weight `rhoEps ρ ε (t - s)` on the curvature kernel, the actual
curvature response has a jointly measurable version on a positive terminal slab,
continuous in time and position for every path. Each evaluation is almost surely
the lower-cutoff limit of the pathwise integral against `W` (TeX 1871, 7750–7757). -/
theorem IsInitialClassFlow.exists_sampleContinuous_slab_cutoffCurvatureResponse
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B) (hκ : κ < 1)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbT : b ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε)
    (hW : IsCylindricalWiener 𝓕 P W) :
    ∃ U : (Icc a b × Torus2) × Ω → OneFormVal 𝔤, Measurable U ∧
      (∀ ω, Continuous fun p => U (p, ω)) ∧
      ∀ p : Icc a b × Torus2, ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω)
        (fun s y => rhoEps ρ ε ((p.1 : ℝ) - s) • q s y p.1 p.2) r p.1)
        (𝓝[>] (0 : ℝ)) (𝓝 (U (p, ω))) := by
  have hw : ContDiff ℝ (⊤ : ℕ∞) (rhoEps ρ ε) := hρ.1.comp (contDiff_const.mul contDiff_id)
  refine hI.exists_sampleContinuous_slab_weightedCurvatureResponse_of_rows hκ ha hab hbT
    hq hw hε (fun s hs => rhoEps_eq_zero_of_mem_Icc_lag hρ hε hs) hW ?_
  intro t x
  let t' : ℝ≥0 := ⟨t, t.2.1.le⟩
  have ht : 0 < t' := NNReal.coe_pos.mp t.2.1
  obtain ⟨F, _, X, _, hXRep, hPath, hFRep, _⟩ :=
    hI.exists_tested_cutoffCurvatureResponse_sameWiener hκ ht t.2.2 hq hρ hε hW 0
  refine ⟨F x, hFRep x, ?_⟩
  filter_upwards [hXRep x, hPath x] with ω hXω hPω
  rwa [← hXω]

/-- The actual regulated curvature response at a fixed positive terminal time has a
version that is continuous on the torus for every `ω` and jointly measurable in `(x, ω)`.
At each `x` it is almost surely the positive lower-cutoff limit of the frozen pathwise
integral against the same Wiener process `W`. -/
theorem IsInitialClassFlow.exists_continuous_torus_cutoffCurvatureResponse
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B) (hκ : κ < 1)
    {b : ℝ≥0} (hb : 0 < b) (hbT : (b : ℝ) ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε)
    (hW : IsCylindricalWiener 𝓕 P W) :
    ∃ U : Ω → C(Torus2, OneFormVal 𝔤),
      Measurable (fun p : Torus2 × Ω => U p.2 p.1) ∧
      ∀ x, ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω)
        (fun s y => rhoEps ρ ε ((b : ℝ) - s) • q s y b x) r b)
        (𝓝[>] (0 : ℝ)) (𝓝 (U ω x)) := by
  obtain ⟨U₀, hU₀, hUcont, hUlim⟩ := hI.exists_sampleContinuous_slab_cutoffCurvatureResponse
    hκ (NNReal.coe_pos.mpr hb) (le_refl (b : ℝ)) hbT hq hρ hε hW
  let pt : Icc (b : ℝ) b := ⟨(b : ℝ), le_rfl, le_rfl⟩
  refine ⟨fun ω => ⟨fun x => U₀ ((pt, x), ω),
    (hUcont ω).comp (continuous_const.prodMk continuous_id)⟩, ?_, fun x => ?_⟩
  · have hpair : Measurable (fun p : Torus2 × Ω =>
        (((pt, p.1) : Icc (b : ℝ) b × Torus2), p.2)) :=
      (measurable_const.prodMk measurable_fst).prodMk measurable_snd
    exact hU₀.comp hpair
  · filter_upwards [hUlim (pt, x)] with ω hω
    exact hω

end MovingCutoffResponse

end YangMillsGlobal

end
