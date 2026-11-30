/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalKernelTerminalRegulator
public import YangMillsGlobal.Frozen.Initial.IsInitialClassFlow
public import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import YangMillsGlobal.Heat.KernelRowBounds
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.SmoothData.EnergyIdentity

/-!
# The initial regularized covariant noise integral

The curvature weight in the initial class is time-integrable. Together
with the regulator's positive-lag support and the covariant kernel
bounds, it controls the closed initial rows. Continuity of the lower
cutoff version then gives the full pathwise initial-face limit.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

local instance : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

private theorem integrableOn_Ioc_of_power_bound {f : ℝ → ℝ} {T α : ℝ}
    (hT : 0 ≤ T) (hα : α < 1) (C : ℝ≥0)
    (hf : AEStronglyMeasurable f ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) T)))
    (hC : ∀ t ∈ Ioc (0 : ℝ) T, ‖f t‖ ≤ (C : ℝ) * t ^ (-α)) :
    IntegrableOn f (Ioc (0 : ℝ) T) volume ∧
      ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
        (∫ r in a..b, f r) ≤ (C : ℝ) * b ^ (1 - α) / (1 - α) := by
  have hp (a b : ℝ) (hab : a ≤ b) :
      IntegrableOn (fun t => (C : ℝ) * t ^ (-α)) (Ioc a b) volume := by
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -α)).const_mul _)
  have hInt : IntegrableOn f (Ioc (0 : ℝ) T) volume :=
    (hp 0 T hT).mono' hf (ae_restrict_of_forall_mem measurableSet_Ioc hC)
  refine ⟨hInt, fun a b ha hab hb => ?_⟩
  have hsub : Ioc a b ⊆ Ioc (0 : ℝ) T := fun _ ht => ⟨ha.trans_lt ht.1, ht.2.trans hb⟩
  calc
    (∫ r in a..b, f r) ≤ ∫ r in a..b, (C : ℝ) * r ^ (-α) := by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
      exact integral_mono_ae (hInt.mono_set hsub) (hp a b hab)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
          (le_abs_self (f t)).trans (by simpa only [Real.norm_eq_abs] using hC t (hsub ht)))
    _ = (C : ℝ) * ((b ^ (1 - α) - a ^ (1 - α)) / (1 - α)) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
        show -α + 1 = 1 - α by ring]
    _ ≤ _ := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_nonneg ha _)) C.coe_nonneg)
        (by linarith)

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem continuous_curvature01_slab (S : YMHSetting n 𝔤 V) {a b : ℝ} (hab : a < b)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc a b ×ˢ univ)) :
    Continuous (fun q : Icc a b × Torus2 => curvature S (B q.1) q.2 0 1) := by
  apply continuous_torusLift_slab (f := fun r x => curvature S (B r) x 0 1)
  have hc (k : Fin 2) :
      ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2) k)
        (Icc a b ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) k).contDiff.comp_contDiffOn hB
  have hp (j k : Fin 2) := contDiffOn_torusPartial_lift
    (f := fun r x => B r x k) hab (m := 0) (by simpa only [zero_add] using hc k) j
  have hb := (S.bracket.toContinuousBilinearMap.continuous.comp_continuousOn
    (hc 0).continuousOn).clm_apply (hc 1).continuousOn
  exact ((hp 0 1).continuousOn.sub (hp 1 0).continuousOn).add hb

private theorem continuousOn_curvatureSup_positive (S : YMHSetting n 𝔤 V) {T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B) :
    ContinuousOn (fun r => ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) (Ioc 0 T) := by
  intro r hr
  let a := r / 2
  have ha : 0 < a := half_pos hr.1
  have har : a < r := half_lt_self hr.1
  have hslab : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc a T ×ˢ univ) :=
    (hB.1.of_le (by simp)).mono (fun q hq => ⟨⟨ha.trans_le hq.1.1, hq.1.2⟩, hq.2⟩)
  let H : C(Icc a T × Torus2, 𝔤) :=
    ⟨_, continuous_curvature01_slab S (har.trans_le hr.2) hslab⟩
  have hc : ContinuousOn (fun r => ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) (Icc a T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert H.curry.continuous.norm using 1
    funext t
    exact (ContinuousMap.norm_eq_iSup_norm (H.curry t)).symm
  refine (hc r ⟨har.le, hr.2⟩).mono_of_mem_nhdsWithin ?_
  have h₁ : Ioi a ∈ 𝓝[Ioc (0 : ℝ) T] r := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds har)
  have h₂ : Ioc (0 : ℝ) T ∈ 𝓝[Ioc (0 : ℝ) T] r := self_mem_nhdsWithin
  filter_upwards [h₁, h₂] with s hs hst
  exact ⟨hs.le, hst.2⟩

/-- The actual spatial curvature supremum in the frozen initial class
is integrable at zero. Its time integral has the explicit power bound
from the weighted curvature hypothesis. -/
theorem IsInitialClassFlow.exists_integral_curvatureSup_le
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B) (hκ : κ < 1) :
    let m (r : ℝ) := ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
    ∃ C : ℝ≥0, IntervalIntegrable m volume 0 T ∧
      ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
        (∫ r in a..b, m r) ≤ (C : ℝ) * b ^ (1 - (1 + κ) / 2) / (1 - (1 + κ) / 2) := by
  let m (r : ℝ) := ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
  let α := (1 + κ) / 2
  have hT : 0 ≤ T := hI.1.1.le
  have hB : IsYMFlowOn S (Ioc 0 T) B := hI.1.2.1
  obtain ⟨c, hc⟩ := hI.2.1
  let C := c.toNNReal
  have hm : AEStronglyMeasurable m ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) T)) :=
    ((continuousOn_curvatureSup_positive S hB).aemeasurable measurableSet_Ioc).aestronglyMeasurable
  have hbound (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) T) : ‖m r‖ ≤ (C : ℝ) * r ^ (-α) := by
    have hp : 0 < r ^ α := Real.rpow_pos_of_pos hr.1 _
    have hz (z : Torus2) : ‖curvature S (B r) z 0 1‖ ≤ (C : ℝ) * r ^ (-α) := by
      rw [Real.rpow_neg hr.1.le, ← div_eq_mul_inv, le_div_iff₀ hp, mul_comm]
      exact ((by simpa only [twoFormNorm_curvature_eq_norm] using hc r hr z) :
        r ^ α * ‖curvature S (B r) z 0 1‖ ≤ c).trans (Real.le_coe_toNNReal _)
    have hb : BddAbove (range fun z : Torus2 => ‖curvature S (B r) z 0 1‖) := by
      refine ⟨(C : ℝ) * r ^ (-α), ?_⟩
      rintro _ ⟨z, rfl⟩
      exact hz z
    have hnonneg : 0 ≤ m r := (norm_nonneg _).trans (le_ciSup hb (0 : Torus2))
    rw [Real.norm_of_nonneg hnonneg]
    exact ciSup_le hz
  have hα : α < 1 := by dsimp only [α]; linarith
  obtain ⟨hi, hh⟩ := integrableOn_Ioc_of_power_bound hT hα C hm hbound
  exact ⟨C, (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 hi, hh⟩

private theorem exists_bound_torusHeatKernel_positive_lag {δ b : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ≥0, ∀ τ ∈ Icc δ b, ∀ y, ‖torusHeatKernel τ y‖ ≤ (C : ℝ) := by
  let A : Set (ℝ × (Fin 2 → ℝ)) := Icc δ b ×ˢ Icc 0 (fun _ => 2 * Real.pi)
  have hA : IsCompact A := isCompact_Icc.prod isCompact_Icc
  have hs : A ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set (Fin 2 → ℝ)) :=
    fun _ hz => ⟨hδ.trans_le hz.1.1, mem_univ _⟩
  obtain ⟨C, hC⟩ := hA.exists_bound_of_continuousOn
    (contDiffOn_torusHeatKernel_lift.continuousOn.mono hs)
  refine ⟨C.toNNReal, fun τ hτ y => ?_⟩
  let z (j : Fin 2) : ℝ := AddCircle.equivIco (2 * Real.pi) 0 (y j)
  have hz : z ∈ Icc (0 : Fin 2 → ℝ) (fun _ => 2 * Real.pi) := by
    refine ⟨fun j => (AddCircle.equivIco _ _ (y j)).2.1, fun j => ?_⟩
    have h : z j < (0 : ℝ) + 2 * Real.pi := (AddCircle.equivIco _ _ (y j)).2.2
    rw [zero_add] at h
    exact h.le
  have he : torusProj z = y := funext fun _ => AddCircle.coe_equivIco
  have h := hC (τ, z) ⟨hτ, hz⟩
  change ‖torusHeatKernel τ (torusProj z)‖ ≤ C at h
  rw [he] at h
  exact h.trans (Real.le_coe_toNNReal _)

private theorem exists_bound_deriv_rhoEps {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (ε b : ℝ) :
    ∃ C : ℝ≥0, ∀ τ ∈ Icc (0 : ℝ) b, ‖deriv (rhoEps ρ ε) τ‖ ≤ (C : ℝ) := by
  have h : ContDiff ℝ (⊤ : ℕ∞) (rhoEps ρ ε) :=
    hρ.1.comp (contDiff_const.mul contDiff_id)
  have hCompact : IsCompact (Icc (0 : ℝ) b) := isCompact_Icc
  obtain ⟨C, hC⟩ := hCompact.exists_bound_of_continuousOn
    (contDiff_infty_iff_deriv.1 h).2.continuous.continuousOn
  exact ⟨C.toNNReal, fun τ ht => (hC τ ht).trans (Real.le_coe_toNNReal _)⟩

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

omit [FiniteDimensional ℝ Y] in
private theorem exists_regularized_operator_envelope
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε b : ℝ} (hε : 0 < ε) (x : Torus2)
    (G : ℝ≥0) (hK : ∀ r ∈ Ioo (0 : ℝ) b, ∀ y,
      ‖K r y b x‖ ≤ (G : ℝ) * torusHeatKernel (b - r) (x - y)) :
    ∃ C : ℝ≥0, ∀ r ∈ Ioc (0 : ℝ) b, ∀ y,
      ‖regularizedCovariantHeatKernel K ρ ε b x r y‖ ≤ (C : ℝ) := by
  obtain ⟨A, hA⟩ := exists_bound_deriv_rhoEps hρ ε b
  obtain ⟨D, hD⟩ := exists_bound_torusHeatKernel_positive_lag (b := b) (pow_pos hε 2)
  refine ⟨A * (G * D), fun r hr y => ?_⟩
  have hLag : 0 ≤ b - r := sub_nonneg.2 hr.2
  by_cases hsmall : b - r ≤ ε ^ 2
  · rw [regularizedCovariantHeatKernel, deriv_rhoEps_eq_zero_of_mem_Icc hρ hε ⟨hLag, hsmall⟩,
      zero_smul, norm_zero]
    positivity
  · have hLag' : ε ^ 2 < b - r := lt_of_not_ge hsmall
    have hrb : r < b := sub_pos.1 ((pow_pos hε 2).trans hLag')
    have hτ : b - r ≤ b := sub_le_self _ hr.1.le
    have hFlat := hD (b - r) ⟨hLag'.le, hτ⟩ (x - y)
    rw [Real.norm_of_nonneg (torusHeatKernel_pos (sub_pos.2 hrb) _).le] at hFlat
    have hkernel : ‖K r y b x‖ ≤ (G : ℝ) * (D : ℝ) :=
      (hK r ⟨hr.1, hrb⟩ y).trans (mul_le_mul_of_nonneg_left hFlat G.coe_nonneg)
    rw [regularizedCovariantHeatKernel, norm_smul, NNReal.coe_mul, NNReal.coe_mul]
    exact mul_le_mul (hA _ ⟨hLag, hτ⟩) hkernel (norm_nonneg _) A.coe_nonneg

private theorem cylindricalKernelRowOn_regularized_eq_upper
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε u b : ℝ} (hε : 0 < ε)
    (x : Torus2) (j : Fin (Module.finrank ℝ Y)) (hub : u ≤ b) (hgap : b - u ≤ ε ^ 2) :
    cylindricalKernelRowOn (regularizedCovariantHeatKernel K ρ ε b x) j 0 b =
      cylindricalKernelRowOn (regularizedCovariantHeatKernel K ρ ε b x) j 0 u := by
  let A : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (0 : ℝ) b
  let B : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (0 : ℝ) u
  let R := cylindricalKernelRow (regularizedCovariantHeatKernel K ρ ε b x) j
  funext z
  change A.indicator R z = B.indicator R z
  by_cases hz : z ∈ B
  · have ha : z ∈ A := ⟨hz.1, hz.2.trans hub⟩
    rw [indicator_of_mem ha, indicator_of_mem hz]
  · rw [indicator_of_notMem hz]
    by_cases ha : z ∈ A
    · rw [indicator_of_mem ha]
      have hu : u < z.1 := lt_of_not_ge (fun h => hz ⟨ha.1, h⟩)
      dsimp only [R]
      rw [cylindricalKernelRow_regularizedCovariantHeatKernel,
        deriv_rhoEps_eq_zero_of_mem_Icc hρ hε ⟨sub_nonneg.2 ha.2, by linarith⟩, zero_smul]
    · exact indicator_of_notMem ha _

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {W : Ω → ℝ → TestDual Y} [IsProbabilityMeasure P]

private theorem exists_regularized_initial_of_operator_bound
    [MeasurableSpace Y] [BorelSpace Y] (hW : IsCylindricalWiener 𝓕 P W)
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T b : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsFundamentalSolOn L T K)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε)
    (hb : 0 < b) (hbT : b ≤ T) (x : Fin 2 → ℝ) (C : ℝ≥0)
    (hC : ∀ r ∈ Ioc (0 : ℝ) b, ∀ y,
      ‖regularizedCovariantHeatKernel K ρ ε b (torusProj x) r y‖ ≤ (C : ℝ)) :
    let J := regularizedCovariantHeatKernel K ρ ε b (torusProj x)
    ∃ F : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y,
      (∀ j, (F j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn J j 0 b) ∧
      ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω) J r b) (𝓝[>] (0 : ℝ))
        (𝓝 (hW.cylindricalVectorIntegral F ω)) := by
  let J := regularizedCovariantHeatKernel K ρ ε b (torusProj x)
  by_cases hsmall : b ≤ ε ^ 2
  · refine ⟨fun _ => 0, fun j => ?_, ?_⟩
    · have h := cylindricalKernelRowOn_regularized_eq_upper K hρ hε (torusProj x) j
        (u := 0) hb.le (by simpa only [sub_zero] using hsmall)
      change _ =ᵐ[volume] cylindricalKernelRowOn J j 0 b
      rw [h]
      simpa only [Submodule.coe_zero, cylindricalKernelRowOn, Ioc_self, preimage_empty,
        indicator_empty, Pi.zero_def] using
        (Lp.coeFn_zero (E := Y) (p := 2) (μ := (volume : Measure (ℝ × Torus2))))
    · filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P)] with ω hω
      have hzero : hW.cylindricalVectorIntegral (fun _ => 0) ω = 0 := by
        simp only [IsCylindricalWiener.cylindricalVectorIntegral, map_zero, hω, Pi.zero_apply,
          zero_smul, Finset.sum_const_zero]
      rw [hzero]
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioc_mem_nhdsGT hb] with r hr
      exact (noisePathIntegral_regularizedCovariantHeatKernel_eq_zero_of_short (W ω) K
        hρ hε (torusProj x) hr.2 ((sub_le_self _ hr.1.le).trans hsmall)).symm
  · let u := b - ε ^ 2 / 2
    have hu : 0 < u := by dsimp only [u]; linarith [lt_of_not_ge hsmall, sq_nonneg ε]
    have hub : u < b := by dsimp only [u]; linarith [pow_pos hε 2]
    have hgap : b - u ≤ ε ^ 2 := by dsimp only [u]; linarith [sq_nonneg ε]
    let t : ℝ≥0 := ⟨u, hu.le⟩
    have ht : 0 < t := NNReal.coe_pos.1 hu
    have hSmooth : KernelSmoothOnPositiveTails J t := by
      intro r hr
      exact ⟨Ioo 0 b, isOpen_Ioo, fun _ hs => ⟨hr.1.trans_le hs.1, hs.2.trans_lt hub⟩,
        contDiffOn_regularizedCovariantHeatKernel_source hK hρ ε hbT x⟩
    have hWin : ∀ r ∈ Ioc (0 : ℝ) (t : ℝ), ∀ y, ‖J r y‖ ≤ (C : ℝ) * r ^ (-(0 : ℝ)) := by
      intro r hr y
      simpa only [neg_zero, Real.rpow_zero, mul_one, J] using hC r ⟨hr.1, hr.2.trans hub.le⟩ y
    let hF := fun j => memLp_cylindricalKernelInitialRow_of_power ht hSmooth j
      (γ := 0) le_rfl (by norm_num) C hWin
    let F (j : Fin (Module.finrank ℝ Y)) := cylindricalKernelInitialInput ht hSmooth (hF j)
    refine ⟨F, fun j => ?_, ?_⟩
    · change _ =ᵐ[volume] cylindricalKernelRowOn J j 0 b
      rw [cylindricalKernelRowOn_regularized_eq_upper K hρ hε (torusProj x) j hub.le hgap]
      exact (hF j).coeFn_toLp
    · obtain ⟨V, hV, hc, he, hz, hlim⟩ :=
        hW.exists_continuous_lowerCutoff_noisePathIntegral_of_power ht hSmooth
          (γ := 0) le_rfl (by norm_num) C hWin
      filter_upwards [hlim] with ω hω
      change Tendsto (fun r => noisePathIntegral (W ω) J r b) (𝓝[>] (0 : ℝ))
        (𝓝 (hW.cylindricalKernelInitialVectorIntegral ht hSmooth hF ω))
      apply hω.2.congr'
      filter_upwards [Ioc_mem_nhdsGT hu] with r hr
      exact (noisePathIntegral_regularizedCovariantHeatKernel_eq_of_upper (W ω) K
        hρ hε (torusProj x) hr.2 hub.le hgap).symm

private theorem exists_curvatureGrowthFactor
    {S : YMHSetting n 𝔤 V} {κ T b : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hI : IsInitialClassFlow S κ T A₀ B) (hκ : κ < 1) (hbT : b ≤ T) :
    ∃ G : ℝ≥0, ∀ r ∈ Ioo (0 : ℝ) b,
      Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
        (∫ s in r..b, ⨆ z : Torus2, ‖curvature S (B s) z 0 1‖)) ≤ (G : ℝ) := by
  obtain ⟨C, _, hC⟩ := hI.exists_integral_curvatureSup_le hκ
  let M := (C : ℝ) * b ^ (1 - (1 + κ) / 2) / (1 - (1 + κ) / 2)
  refine ⟨⟨Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ * M), Real.exp_nonneg _⟩, ?_⟩
  intro r hr
  exact Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_left (hC r b hr.1.le hr.2.le hbT) (by positivity))

/-- The checked scalar square-row comparison with the actual regulator
retains the flat diagonal at twice the lag. -/
theorem integral_norm_sq_regularized_isCovHeatKernel_le
    (act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T r b : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {p : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hp : IsCovHeatKernel act T B p)
    (hr : 0 < r) (hrb : r < b) (hbT : b ≤ T)
    (hB : ∀ s ∈ Ioo r b, ContDiff ℝ 1 (B s ∘ torusProj))
    (ρ : ℝ → ℝ) (ε : ℝ) (x : Torus2) :
    (∫ y, ‖regularizedCovariantHeatKernel p ρ ε b x r y‖ ^ 2) ≤
      (deriv (rhoEps ρ ε) (b - r)) ^ 2 * torusHeatKernel (2 * (b - r)) 0 := by
  simp only [regularizedCovariantHeatKernel, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (Proofs.integral_norm_sq_isCovHeatKernel_le act hskew hp hr hrb hbT hB x) (sq_nonneg _)

/-- The checked curvature square-row comparison gives a finite growth
factor uniform over all positive source times for the initial-class flow. -/
theorem IsInitialClassFlow.exists_integral_norm_sq_regularized_curvature_le
    {S : YMHSetting n 𝔤 V} {κ T b : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B) (hκ : κ < 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (hbT : b ≤ T)
    (ρ : ℝ → ℝ) (ε : ℝ) (x : Torus2) :
    ∃ G : ℝ≥0, ∀ r ∈ Ioo (0 : ℝ) b,
      (∫ y, ‖regularizedCovariantHeatKernel q ρ ε b x r y‖ ^ 2) ≤
        (deriv (rhoEps ρ ε) (b - r)) ^ 2 * ((G : ℝ) ^ 2 * torusHeatKernel (2 * (b - r)) 0) := by
  obtain ⟨G, hG⟩ := exists_curvatureGrowthFactor hI hκ hbT
  refine ⟨G, fun r hr => ?_⟩
  simp only [regularizedCovariantHeatKernel, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (Proofs.integral_norm_sq_isCovHeatKernelCurv_bracket_le
    S hI.1.2.1 hq hr.1 hr.2 hbT x).trans ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.exp_nonneg _) (hG r hr) 2)
    (torusHeatKernel_pos ((mul_pos (by norm_num) (sub_pos.2 hr.2))) _).le

/-- The actual scalar covariant kernel admits the full frozen initial
limit at every fixed positive terminal time. Its value is the cylindrical
integral of the full regularized time-space rows. -/
theorem IsCovHeatKernel.exists_ae_regularizedNoise_initial
    [MeasurableSpace Y] [BorelSpace Y] (hW : IsCylindricalWiener 𝓕 P W)
    (act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T b : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {p : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hp : IsCovHeatKernel act T B p)
    (hB : ∀ r ∈ Ioc (0 : ℝ) T, ContDiff ℝ 1 (B r ∘ torusProj))
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε)
    (hb : 0 < b) (hbT : b ≤ T) (x : Torus2) :
    let J := regularizedCovariantHeatKernel p ρ ε b x
    ∃ F : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y,
      (∀ j, (F j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn J j 0 b) ∧
      ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω) J r b) (𝓝[>] (0 : ℝ))
        (𝓝 (hW.cylindricalVectorIntegral F ω)) := by
  obtain ⟨x, rfl⟩ := torusProj_surjective x
  have hpBound (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) b) (y : Torus2) :
      ‖p r y b (torusProj x)‖ ≤ (↑(1 : ℝ≥0) : ℝ) * torusHeatKernel (b - r) (torusProj x - y) := by
    simp only [NNReal.coe_one, one_mul]
    exact Proofs.norm_isCovHeatKernel_le_torusHeatKernel_of_skew act hskew hp hr.1 hr.2 hbT
      (fun s hs => hB s ⟨hr.1.trans hs.1, hs.2.le.trans hbT⟩) y (torusProj x)
  obtain ⟨C, hC⟩ := exists_regularized_operator_envelope p hρ hε (torusProj x) 1 hpBound
  exact exists_regularized_initial_of_operator_bound hW hp hρ hε hb hbT x C hC

/-- For the actual initial-class Yang–Mills flow and curvature kernel,
the full frozen lower-cutoff limit is the vector integral of the closed
regularized rows on the Euclidean one-form carrier. -/
theorem IsInitialClassFlow.exists_ae_regularizedCurvatureNoise_initial
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {w : Ω → ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsCylindricalWiener 𝓕 μ w)
    {S : YMHSetting n 𝔤 V} {κ T b : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B) (hκ : κ < 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε)
    (hb : 0 < b) (hbT : b ≤ T) (x : Torus2) :
    let J := regularizedCovariantHeatKernel q ρ ε b x
    ∃ F : Fin (Module.finrank ℝ (OneFormVal 𝔤)) → cylindricalIntervalClosure (OneFormVal 𝔤),
      (∀ j, (F j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn J j 0 b) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun r => noisePathIntegral (w ω) J r b) (𝓝[>] (0 : ℝ))
        (𝓝 (hW.cylindricalVectorIntegral F ω)) := by
  obtain ⟨x, rfl⟩ := torusProj_surjective x
  obtain ⟨G, hG⟩ := exists_curvatureGrowthFactor hI hκ hbT
  have hqBound (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) b) (y : Torus2) :
      ‖q r y b (torusProj x)‖ ≤ (G : ℝ) * torusHeatKernel (b - r) (torusProj x - y) :=
    (Proofs.norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel S hI.1.2.1 hq hr.1 hr.2 hbT y
      (torusProj x)).trans (mul_le_mul_of_nonneg_right (hG r hr)
        (torusHeatKernel_pos (sub_pos.2 hr.2) _).le)
  obtain ⟨C, hC⟩ := exists_regularized_operator_envelope q hρ hε (torusProj x) G hqBound
  exact exists_regularized_initial_of_operator_bound hW hq hρ hε hb hbT x C hC


end YangMillsGlobal
