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
import YangMillsGlobal.Heat.KernelRowBounds
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
import YangMillsGlobal.Stochastic.CylindricalKernelCovariance
import YangMillsGlobal.Stochastic.CylindricalKernelInitialRegulator
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Moving-terminal continuity of the actual cutoff curvature response rows

At a fixed positive cutoff, the rows of `r, y ↦ rhoEps ρ ε (t - r) • q r y t x` on the
moving window `(0, t]` have cylindrical-closure representatives that are jointly
continuous in the terminal pair `(t, x) ∈ [0, t₁] × 𝕋²`. The moving support is handled
by extending the kernel by zero past the terminal time, inside the fixed window `(0, t₁]`.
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

private theorem movingCutoffResponseKernel_eq_on_window
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε r b : ℝ} (hε : 0 < ε)
    (hr : r ∈ Ioc (0 : ℝ) b) (x y : Torus2) :
    movingCutoffResponseKernel K ρ ε b x r y = rhoEps ρ ε (b - r) • K r y b x := by
  by_cases h : r < b
  · exact if_pos h
  · have he : r = b := le_antisymm hr.2 (le_of_not_gt h)
    unfold movingCutoffResponseKernel
    rw [if_neg h, he, sub_self,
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
      have hJ : movingCutoffResponseKernel K ρ ε b x z.1 z.2 = 0 := if_neg hlt
      simp only [cylindricalKernelRowOn,
        indicator_of_mem (show z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) t₁ from hz'),
        cylindricalKernelRow_eq_adjoint, hJ, map_zero, ContinuousLinearMap.zero_apply]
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
    (hρt.continuousOn.smul hRaw).congr fun w (hw : r < (w.1 : ℝ)) => if_pos hw
  have hB : ContinuousOn f B := by
    have hZero : ContinuousOn (fun _ : Icc (0 : ℝ) t₁ × X => (0 : Y →L[ℝ] Y)) B :=
      continuousOn_const
    refine hZero.congr fun w hw => ?_
    have hw' : (w.1 : ℝ) < r + ε ^ 2 := hw
    change (if r < (w.1 : ℝ) then rhoEps ρ ε ((w.1 : ℝ) - r) •
      K r (torusProj η) (w.1 : ℝ) (torusProj w.2) else 0) = 0
    by_cases h : r < (w.1 : ℝ)
    · rw [if_pos h, rhoEps_eq_zero_of_mem_Icc_lag hρ hε ⟨sub_nonneg.2 h.le, by linarith⟩,
        zero_smul]
    · exact if_neg h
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
      if_pos hsb]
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
  · rw [show movingCutoffResponseKernel q ρ ε b x s y = 0 from if_neg hsb, norm_zero]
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

end MovingCutoffResponse

end YangMillsGlobal

end
