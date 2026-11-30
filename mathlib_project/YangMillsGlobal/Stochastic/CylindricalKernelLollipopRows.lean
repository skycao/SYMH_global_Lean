/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.CurvNorm.TwoFormL1LinfNorm
public import YangMillsGlobal.Stochastic.CylindricalKernelVectorVersion
public import YangMillsGlobal.Heat.KernelRowBounds

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.LocalAtTarget
import YangMillsGlobal.Heat.CurvatureNormTransfers
import YangMillsGlobal.Stochastic.RefinedExpectations
import YangMillsGlobal.Stochastic.ShiftedLinearField

/-!
# Time-space rows for the unregularized lollipop

For a fixed terminal point of the actual curved heat kernel, the squared spatial
row has the inverse-lag bound. Integrating it in time gives the logarithmic bound
for a whole row and the interval-length bound for an increment with the same terminal time.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

private theorem integral_inv_terminalLag_Ioc {a b τ : ℝ} (hab : a ≤ b) (hbτ : b < τ) :
    (∫ u in Ioc a b, (τ - u)⁻¹) = Real.log ((τ - a) / (τ - b)) := by
  rw [← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x⁻¹) τ]
  exact integral_inv_of_pos (sub_pos.mpr hbτ) (sub_pos.mpr (hab.trans_lt hbτ))

private theorem lintegral_inv_terminalLag_Ioc {a b τ : ℝ} (hab : a ≤ b) (hbτ : b < τ) :
    (∫⁻ u in Ioc a b, ENNReal.ofReal (τ - u)⁻¹) =
      ENNReal.ofReal (Real.log ((τ - a) / (τ - b))) := by
  have hnonzero : ∀ u ∈ Icc a b, τ - u ≠ 0 :=
    fun _ hu => (sub_pos.mpr (hu.2.trans_lt hbτ)).ne'
  have hcont : ContinuousOn (fun u : ℝ => (τ - u)⁻¹) (Icc a b) :=
    (continuous_const.sub continuous_id).continuousOn.inv₀ hnonzero
  have hint : IntegrableOn (fun u : ℝ => (τ - u)⁻¹) (Ioc a b) :=
    (hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · rw [integral_inv_terminalLag_Ioc hab hbτ]
  · exact ae_restrict_of_forall_mem measurableSet_Ioc fun _ hu =>
      inv_nonneg.mpr (sub_nonneg.mpr (hu.2.trans hbτ.le))

/-- The inverse terminal-lag integral is bounded by the window length over the smallest lag. -/
theorem log_terminalLag_le_length_div {a b τ : ℝ} (hab : a ≤ b) (hbτ : b < τ) :
    Real.log ((τ - a) / (τ - b)) ≤ (b - a) / (τ - b) := by
  have hden := sub_pos.mpr hbτ
  calc
    _ ≤ (τ - a) / (τ - b) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr (hab.trans_lt hbτ)) hden)
    _ = _ := by rw [div_sub_one hden.ne']; congr 1; ring

section GenericRows

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The squared time-space row norm on `(a,b]` is at most the time integral of the
spatial squared operator norms. -/
private theorem lintegral_enorm_sq_cylindricalKernelRowOn_le_timeSlices
    (K : ℝ → Torus2 → Y →L[ℝ] Y) (j : Fin (Module.finrank ℝ Y)) (a b : ℝ) :
    (∫⁻ z : ℝ × Torus2, ‖cylindricalKernelRowOn K j a b z‖ₑ ^ (2 : ℕ)) ≤
      ∫⁻ s in Ioc a b, ∫⁻ y : Torus2, ‖K s y‖ₑ ^ (2 : ℕ) := by
  rw [Measure.volume_eq_prod]
  refine (lintegral_prod_le
    (fun z : ℝ × Torus2 => ‖cylindricalKernelRowOn K j a b z‖ₑ ^ (2 : ℕ))).trans ?_
  calc
    _ ≤ ∫⁻ s, (Ioc a b).indicator (fun s => ∫⁻ y : Torus2, ‖K s y‖ₑ ^ (2 : ℕ)) s := by
      apply lintegral_mono
      intro s
      by_cases hs : s ∈ Ioc a b
      · rw [indicator_of_mem hs]
        apply lintegral_mono
        intro y
        change ‖cylindricalKernelRowOn K j a b (s, y)‖ₑ ^ (2 : ℕ) ≤ ‖K s y‖ₑ ^ (2 : ℕ)
        have hmem : (s, y) ∈ (Prod.fst ⁻¹' Ioc a b : Set (ℝ × Torus2)) := hs
        have hrow : ‖cylindricalKernelRow K j (s, y)‖ ≤ ‖K s y‖ := by
          rw [cylindricalKernelRow_eq_adjoint]
          calc
            _ ≤ ‖(K s y).adjoint‖ * ‖stdOrthonormalBasis ℝ Y j‖ :=
              (K s y).adjoint.le_opNorm _
            _ = ‖K s y‖ := by
              rw [ContinuousLinearMap.adjoint.norm_map,
                (stdOrthonormalBasis ℝ Y).norm_eq_one j, mul_one]
        rw [cylindricalKernelRowOn, indicator_of_mem hmem, ← ofReal_norm, ← ofReal_norm]
        exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal hrow) 2
      · rw [indicator_of_notMem hs]
        have hz (y : Torus2) : cylindricalKernelRowOn K j a b (s, y) = 0 := by
          rw [cylindricalKernelRowOn]
          exact indicator_of_notMem
            (show (s, y) ∉ (Prod.fst ⁻¹' Ioc a b : Set (ℝ × Torus2)) from hs) _
        simp only [hz, enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), lintegral_zero, le_refl]
    _ = _ := by rw [lintegral_indicator measurableSet_Ioc]

/-- A row on `(a,b]` of a kernel continuous on a set containing the strip is
a.e.-strongly measurable. -/
private theorem aestronglyMeasurable_cylindricalKernelRowOn_of_continuousOn
    (K : ℝ → Torus2 → Y →L[ℝ] Y) (j : Fin (Module.finrank ℝ Y)) {a b : ℝ}
    {U : Set (ℝ × Torus2)} (hK : ContinuousOn (fun z : ℝ × Torus2 => K z.1 z.2) U)
    (hD : (Prod.fst ⁻¹' Ioc a b : Set (ℝ × Torus2)) ⊆ U) :
    AEStronglyMeasurable (cylindricalKernelRowOn K j a b) volume := by
  classical
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let b₀ := stdOrthonormalBasis ℝ Y j
  have hEq : cylindricalKernelRow K j = fun z => (K z.1 z.2).adjoint b₀ :=
    funext (cylindricalKernelRow_eq_adjoint K j)
  have hRow : ContinuousOn (cylindricalKernelRow K j) (Prod.fst ⁻¹' Ioc a b) := by
    rw [hEq]
    exact ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp_continuousOn
      (hK.mono hD)).clm_apply (continuousOn_const (c := b₀))
  have hR : Measurable (cylindricalKernelRowOn K j a b) :=
    hRow.measurable_piecewise continuousOn_const (measurableSet_Ioc.preimage measurable_fst)
  exact hR.aestronglyMeasurable

/-- Row `L²` bound from a pointwise-in-time inverse-lag bound on the spatial squared norm. -/
theorem lintegral_enorm_sq_cylindricalKernelRowOn_le_log
    (K : ℝ → Torus2 → Y →L[ℝ] Y) (j : Fin (Module.finrank ℝ Y)) {a b τ c : ℝ}
    (hab : a ≤ b) (hbτ : b < τ) (hc : 0 ≤ c)
    (hint : ∀ s ∈ Ioc a b, Integrable (fun y => ‖K s y‖ ^ 2))
    (hK : ∀ s ∈ Ioc a b, (∫ y, ‖K s y‖ ^ 2) ≤ c * (τ - s)⁻¹) :
    (∫⁻ z : ℝ × Torus2, ‖cylindricalKernelRowOn K j a b z‖ₑ ^ (2 : ℕ)) ≤
      ENNReal.ofReal (c * Real.log ((τ - a) / (τ - b))) := by
  refine (lintegral_enorm_sq_cylindricalKernelRowOn_le_timeSlices K j a b).trans ?_
  calc
    (∫⁻ s in Ioc a b, ∫⁻ y : Torus2, ‖K s y‖ₑ ^ (2 : ℕ)) ≤
        ∫⁻ s in Ioc a b, ENNReal.ofReal c * ENNReal.ofReal (τ - s)⁻¹ := by
      refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
      have h1 : (∫⁻ y : Torus2, ‖K s y‖ₑ ^ (2 : ℕ)) = ENNReal.ofReal (∫ y, ‖K s y‖ ^ 2) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hint s hs) (ae_of_all _ fun y => sq_nonneg _)]
        refine lintegral_congr fun y => ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      rw [h1, ← ENNReal.ofReal_mul hc]
      exact ENNReal.ofReal_le_ofReal (hK s hs)
    _ = ENNReal.ofReal c * ENNReal.ofReal (Real.log ((τ - a) / (τ - b))) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_inv_terminalLag_Ioc hab hbτ]
    _ = _ := (ENNReal.ofReal_mul hc).symm

/-- Membership in `L²` and the square-root form of the logarithmic row bound. -/
private theorem memLp_and_eLpNorm_cylindricalKernelRowOn_le_log
    (K : ℝ → Torus2 → Y →L[ℝ] Y) (j : Fin (Module.finrank ℝ Y)) {a b τ c : ℝ}
    (hab : a ≤ b) (hbτ : b < τ) (hc : 0 ≤ c)
    (hint : ∀ s ∈ Ioc a b, Integrable (fun y => ‖K s y‖ ^ 2))
    (hK : ∀ s ∈ Ioc a b, (∫ y, ‖K s y‖ ^ 2) ≤ c * (τ - s)⁻¹)
    (hR : AEStronglyMeasurable (cylindricalKernelRowOn K j a b) volume) :
    MemLp (cylindricalKernelRowOn K j a b) 2 volume ∧
      eLpNorm (cylindricalKernelRowOn K j a b) 2 volume ≤
        ENNReal.ofReal (Real.sqrt (c * Real.log ((τ - a) / (τ - b)))) := by
  let R := cylindricalKernelRowOn K j a b
  have hlint := lintegral_enorm_sq_cylindricalKernelRowOn_le_log K j hab hbτ hc hint hK
  have hQ : 0 ≤ c * Real.log ((τ - a) / (τ - b)) :=
    mul_nonneg hc (Real.log_nonneg ((one_le_div (sub_pos.mpr hbτ)).mpr (by linarith)))
  have he : (∫⁻ z, ‖R z‖ₑ ^ (2 : ℝ)) = ∫⁻ z, ‖R z‖ₑ ^ (2 : ℕ) :=
    lintegral_congr fun z => by exact_mod_cast ENNReal.rpow_natCast ‖R z‖ₑ 2
  have hE : eLpNorm R 2 volume = (∫⁻ z, ‖R z‖ₑ ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hR, ENNReal.toReal_ofNat,
      he]
  have hle : eLpNorm R 2 volume ≤
      ENNReal.ofReal (Real.sqrt (c * Real.log ((τ - a) / (τ - b)))) := by
    rw [hE, Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg hQ (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
    exact ENNReal.rpow_le_rpow hlint (by norm_num)
  refine ⟨?_, hle⟩
  change eLpNorm R 2 volume < ∞
  exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

end GenericRows

section TerminalRows

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- A fixed-terminal-point row of a fundamental solution is smooth on every compact tail
`[r,b]` with `a < r ≤ b < τ`. -/
private theorem kernelSmoothOnTailsFrom_terminalRow
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T τ : ℝ}
    {q : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y}
    (hq : IsFundamentalSolOn L T q) {a : ℝ} (ha : 0 ≤ a) {b : ℝ≥0}
    (hbτ : (b : ℝ) < τ) (hτT : τ ≤ T) (x : Torus2) :
    KernelSmoothOnTailsFrom (fun s y => q s y τ x) a b := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  intro r hr
  refine ⟨Ioo 0 τ, isOpen_Ioo,
    fun u hu => ⟨ha.trans_lt (hr.1.trans_le hu.1), hu.2.trans_lt hbτ⟩, ?_⟩
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => (z.1, z.2, τ, ξ)) :=
    contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  exact hq.1.comp (s := Ioo 0 τ ×ˢ (univ : Set (Fin 2 → ℝ))) hg.contDiffOn
    (fun z hz => ⟨hz.1.1, hz.1.2, hτT⟩)

/-- A fixed-terminal-point row of a fundamental solution is continuous on `(0,τ) × 𝕋²`. -/
private theorem continuousOn_terminalRow
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T τ : ℝ}
    {q : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y}
    (hq : IsFundamentalSolOn L T q) (hτT : τ ≤ T) (x : Torus2) :
    ContinuousOn (fun z : ℝ × Torus2 => q z.1 z.2 τ x) (Ioo 0 τ ×ˢ (univ : Set Torus2)) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let P : ℝ × (Fin 2 → ℝ) → ℝ × Torus2 := Prod.map id torusProj
  have hP : IsOpenQuotientMap P :=
    IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap
  rw [continuousOn_iff_continuous_domRestrict]
  apply (hP.restrictPreimage (Ioo 0 τ ×ˢ (univ : Set Torus2))).continuous_comp_iff.mp
  let R (z : ℝ × (Fin 2 → ℝ)) : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) := (z.1, z.2, τ, ξ)
  have hR : Continuous R :=
    continuous_fst.prodMk (continuous_snd.prodMk (continuous_const.prodMk continuous_const))
  exact hq.1.continuousOn.comp_continuous (hR.comp continuous_subtype_val)
    (fun z => ⟨z.property.1.1, z.property.1.2, hτT⟩)

end TerminalRows

section ActualRows

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The Gronwall exponential `exp (2 ‖[·,·]‖ ∫₀^τ sup_z |F_B(r,z)_{01}| dr)`. -/
@[expose] noncomputable def lollipopRowGronwallFactor (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (τ : ℝ) : ℝ :=
  Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
    ∫ r in (0 : ℝ)..τ, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖)

/-- Time-space `L²` bounds for a row of the actual curved kernel with fixed terminal point `τ`,
including `a = 0`. The first bound keeps the full-window logarithm. The second is the
increment bound for a window `(a,b]` with the same terminal time. -/
theorem exists_const_memLp_and_eLpNorm_row_curv_bracket_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {T a b τ : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
      (_hB : IsYMFlowOn S (Ioc 0 T) B)
      (_hH : twoFormL1LinfNorm (fun r => curvature S (B r)) 0 T ≠ ⊤)
      {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      (_hq : IsCovHeatKernelCurv S S.bracket T B q)
      (_ha : 0 ≤ a) (_hab : a ≤ b) (_hbτ : b < τ) (_hτT : τ ≤ T) (_hlag : τ - a ≤ 2)
      (x : Torus2) (j : Fin (Module.finrank ℝ (OneFormVal 𝔤))),
      MemLp (cylindricalKernelRowOn (fun s y => q s y τ x) j a b) 2 volume ∧
      eLpNorm (cylindricalKernelRowOn (fun s y => q s y τ x) j a b) 2 volume ≤
        ENNReal.ofReal (lollipopRowGronwallFactor S B τ *
          Real.sqrt (C * Real.log ((τ - a) / (τ - b)))) ∧
      eLpNorm (cylindricalKernelRowOn (fun s y => q s y τ x) j a b) 2 volume ≤
        ENNReal.ofReal (lollipopRowGronwallFactor S B τ *
          Real.sqrt (C * ((b - a) / (τ - b)))) := by
  obtain ⟨C, hC, hdiag⟩ := exists_torusHeatKernel_two_mul_zero_le_div_of_le_two
  refine ⟨C, hC, ?_⟩
  intro S T a b τ B hB hH q hq ha hab hbτ hτT hlag x j
  have hτ0 : 0 ≤ τ := ha.trans (hab.trans hbτ.le)
  have hInt : IntervalIntegrable (fun r => ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) volume 0 τ :=
    intervalIntegrable_iSup_curvature01_of_twoFormL1LinfNorm_ne_top S hτ0 hτT
      (hB.mono fun u hu => ⟨hu.1, hu.2.trans hτT⟩) (fun _ _ => rfl) hH
  set M : ℝ := lollipopRowGronwallFactor S B τ with hM
  have hM0 : 0 ≤ M := Real.exp_nonneg _
  have hspatial : ∀ s ∈ Ioc a b, (∫ y, ‖q s y τ x‖ ^ 2) ≤ (M ^ 2 * C) * (τ - s)⁻¹ := by
    intro s hs
    have hs0 : 0 < s := ha.trans_lt hs.1
    have hsτ : s < τ := hs.2.trans_lt hbτ
    have h1 := Proofs.integral_norm_sq_isCovHeatKernelCurv_bracket_le S hB hq hs0 hsτ hτT x
    have hI : (∫ r in s..τ, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) ≤
        ∫ r in (0 : ℝ)..τ, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖ :=
      intervalIntegral.integral_mono_interval hs0.le hsτ.le le_rfl
        (ae_restrict_of_forall_mem measurableSet_Ioc
          fun u _ => Real.iSup_nonneg fun z => norm_nonneg _) hInt
    have hexp : Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
          ∫ r in s..τ, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (Real.exp_nonneg _)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hI
          (mul_nonneg zero_le_two (norm_nonneg _)))) 2
    have hdiag' := hdiag (τ - s) (sub_pos.mpr hsτ) (by linarith [hs.1])
    refine h1.trans ?_
    calc
      _ ≤ Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
          ∫ r in s..τ, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) ^ 2 * (C / (τ - s)) :=
        mul_le_mul_of_nonneg_left hdiag' (sq_nonneg _)
      _ ≤ M ^ 2 * (C / (τ - s)) :=
        mul_le_mul_of_nonneg_right hexp (div_nonneg hC.le (sub_pos.mpr hsτ).le)
      _ = _ := by rw [div_eq_mul_inv, mul_assoc]
  have hint : ∀ s ∈ Ioc a b, Integrable (fun y => ‖q s y τ x‖ ^ 2) := fun s hs => by
    have hm := Proofs.memLp_fundamentalSol_row (show IsFundamentalSolOn _ _ q from hq)
      (ha.trans_lt hs.1) (hs.2.trans_lt hbτ) hτT x
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hMeas : AEStronglyMeasurable (cylindricalKernelRowOn (fun s y => q s y τ x) j a b)
      volume :=
    aestronglyMeasurable_cylindricalKernelRowOn_of_continuousOn (fun s y => q s y τ x) j
      (U := Ioo 0 τ ×ˢ (univ : Set Torus2))
      (continuousOn_terminalRow (show IsFundamentalSolOn _ _ q from hq) hτT x)
      (fun z hz => ⟨⟨ha.trans_lt hz.1, hz.2.trans_lt hbτ⟩, mem_univ _⟩)
  obtain ⟨hmem, hnorm⟩ := memLp_and_eLpNorm_cylindricalKernelRowOn_le_log
    (fun s y => q s y τ x) j hab hbτ (mul_nonneg (sq_nonneg M) hC.le) hint hspatial hMeas
  have hsqrt : Real.sqrt (M ^ 2 * C * Real.log ((τ - a) / (τ - b))) =
      M * Real.sqrt (C * Real.log ((τ - a) / (τ - b))) := by
    rw [mul_assoc, Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM0]
  rw [hsqrt] at hnorm
  refine ⟨hmem, hnorm, hnorm.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (log_terminalLag_le_length_div hab hbτ) hC.le)) hM0

/-- Same-terminal increment of two `L²` classes representing the rows on `(a,t₂]` and `(a,t₁]`. -/
theorem exists_const_eLpNorm_sub_rows_curv_bracket_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {T a t₁ t₂ τ : ℝ}
      {B : ℝ → Torus2 → OneFormVal 𝔤}
      (_hB : IsYMFlowOn S (Ioc 0 T) B)
      (_hH : twoFormL1LinfNorm (fun r => curvature S (B r)) 0 T ≠ ⊤)
      {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      (_hq : IsCovHeatKernelCurv S S.bracket T B q)
      (_ha : 0 ≤ a) (_h₁ : a ≤ t₁) (_h₂ : t₁ ≤ t₂) (_hbτ : t₂ < τ) (_hτT : τ ≤ T)
      (_hlag : τ - a ≤ 2) (x : Torus2) (j : Fin (Module.finrank ℝ (OneFormVal 𝔤)))
      (f g : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2)))
      (_hf : f =ᵐ[volume] cylindricalKernelRowOn (fun s y => q s y τ x) j a t₂)
      (_hg : g =ᵐ[volume] cylindricalKernelRowOn (fun s y => q s y τ x) j a t₁),
      eLpNorm (⇑(f - g)) 2 volume ≤
        ENNReal.ofReal (lollipopRowGronwallFactor S B τ *
          Real.sqrt (C * ((t₂ - t₁) / (τ - t₂)))) := by
  obtain ⟨C, hC, h⟩ := exists_const_memLp_and_eLpNorm_row_curv_bracket_le (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨C, hC, ?_⟩
  intro S T a t₁ t₂ τ B hB hH q hq ha h₁ h₂ hbτ hτT hlag x j f g hf hg
  have hd := ae_sub_cylindricalKernelRowOn_of_le (fun s y => q s y τ x) j h₁ h₂ f g hf hg
  rw [eLpNorm_congr_ae hd]
  exact (h S hB hH hq (ha.trans h₁) h₂ hbτ hτT (by linarith) x j).2.2

/-- Rows of the actual curved kernel on `(a,b]`, `b < τ`, lie in the cylindrical interval
closure (any `a ≥ 0`, including `a = 0`): the kernel is smooth on every tail
`[r,b] ⊆ (0,τ)` because it is a fundamental solution on `0 < s < τ ≤ T`. -/
theorem exists_mem_cylindricalIntervalClosure_row_curv_bracket
    (S : YMHSetting n 𝔤 V) {T a b τ : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hH : twoFormL1LinfNorm (fun r => curvature S (B r)) 0 T ≠ ⊤)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    (ha : 0 ≤ a) (hab : a < b) (hbτ : b < τ) (hτT : τ ≤ T) (hlag : τ - a ≤ 2)
    (x : Torus2) (j : Fin (Module.finrank ℝ (OneFormVal 𝔤))) :
    ∃ F : cylindricalIntervalClosure (OneFormVal 𝔤),
      (F : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (fun s y => q s y τ x) j a b := by
  obtain ⟨C, hC, h⟩ := exists_const_memLp_and_eLpNorm_row_curv_bracket_le (n := n) (𝔤 := 𝔤) (V := V)
  have hF := (h S hB hH hq ha hab.le hbτ hτT hlag x j).1
  let b' : ℝ≥0 := ⟨b, ha.trans hab.le⟩
  have hmem := cylindricalKernelInputFromLp_mem_closure (K := fun s y => q s y τ x) (a := a)
    (T := b') (j := j) ha hab
    (kernelSmoothOnTailsFrom_terminalRow (show IsFundamentalSolOn _ _ q from hq) ha hbτ hτT x) hF
  exact ⟨⟨hF.toLp _, hmem⟩, hF.coeFn_toLp⟩

end ActualRows

end YangMillsGlobal

end
