/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import YangMillsGlobal.Frozen.Section9.TorusHeatKernel
public import YangMillsGlobal.Heat.RoughPropagation

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.LocalAtTarget
import YangMillsGlobal.Heat.KernelRowBounds
import YangMillsGlobal.Heat.RoughStartScalarLp
import YangMillsGlobal.Heat.TransportParametrix
import YangMillsGlobal.Stochastic.CylindricalKernelChaining
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import YangMillsGlobal.YMFlow.TorusCalculus

/-!
# Dyadic aggregation of heat-rectangle supremum moments

The supremum over `Ioc 0 S ×ˢ Icc 0 T` is the countable supremum of the suprema over the closed
bands `Icc (r n) (2 * r n) ×ˢ Icc 0 T`, with `r n = 2⁻¹ ^ (n + 1) * S`. Band moment bounds
`B * ofReal (r n) ^ α` therefore sum to a geometric series.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

section HeatSmoothingTest

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The spatial test for a component of the flat heat smoothing at `x`. -/
@[expose] noncomputable def torusHeatSmoothingTest {r : ℝ} (hr : 0 < r) (x : Torus2) (v : E) :
    C(Torus2, E) :=
  ⟨fun y => torusHeatKernel r (x - y) • v,
    ((continuous_torusHeatKernel hr).comp (continuous_const.sub continuous_id)).smul
      continuous_const⟩

@[simp] theorem torusHeatSmoothingTest_apply {r : ℝ} (hr : 0 < r) (x y : Torus2) (v : E) :
    torusHeatSmoothingTest hr x v y = torusHeatKernel r (x - y) • v := rfl

/-- The smoothing test has spatial `L¹` mass equal to the component norm. -/
theorem integral_norm_torusHeatSmoothingTest {r : ℝ} (hr : 0 < r) (x : Torus2) (v : E) :
    (∫ y, ‖torusHeatSmoothingTest hr x v y‖) = ‖v‖ := by
  have hTime : (Real.toNNReal r : ℝ) = r := Real.coe_toNNReal r hr.le
  have hr' : (0 : ℝ) < Real.toNNReal r := by
    rw [hTime]
    exact hr
  have hMass : (∫ y, torusHeatKernel r (x - y)) = 1 := by
    have h := flatHeatEvolution_apply_pos_kernel_sub hr' (ContinuousMap.const Torus2 (1 : ℝ)) x
    have hOne := congrArg (fun f : C(Torus2, ℝ) => f x)
      (flatHeatEvolution_const (Real.toNNReal r) (1 : ℝ))
    simpa only [hTime, ContinuousMap.const_apply, smul_eq_mul, mul_one] using h.symm.trans hOne
  simp only [torusHeatSmoothingTest_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (torusHeatKernel_pos hr _)]
  rw [integral_mul_const, hMass, one_mul]

/-- The squared spatial `L²` mass has the two-dimensional smoothing bound. -/
theorem exists_integral_norm_sq_torusHeatSmoothingTest_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ} (hr : 0 < r), r ≤ 1 → ∀ (x : Torus2) (v : E),
      (∫ y, ‖torusHeatSmoothingTest hr x v y‖ ^ 2) ≤ (C / r) * ‖v‖ ^ 2 := by
  obtain ⟨C, hC, hBound⟩ := Proofs.exists_torusHeatKernel_two_mul_zero_le_div
  refine ⟨C, hC, ?_⟩
  intro r hr hr₁ x v
  simp only [torusHeatSmoothingTest_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (torusHeatKernel_pos hr _), mul_pow]
  rw [integral_mul_const, Proofs.integral_torusHeatKernel_sub_sq hr]
  exact mul_le_mul_of_nonneg_right (hBound r hr hr₁) (sq_nonneg _)

end HeatSmoothingTest

/-- Testing a continuous cutoff field with the spatial smoothing test gives the corresponding
component of the frozen heat flow. -/
theorem inner_heatFlow_torusContinuousTestDual_eq_integral_smoothingTest
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {r : ℝ} (hr : 0 < r) (f : C(Torus2, E)) (x : Torus2) (v : E) :
    inner ℝ (heatFlow r (torusContinuousTestDual f) x) v =
      ∫ y, inner ℝ (f y) (torusHeatSmoothingTest hr x v y) := by
  have hf : Integrable (⇑f) :=
    f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hIntegrable : Integrable (fun y => torusHeatKernel r (x - y) • f y) :=
    (((continuous_torusHeatKernel hr).comp (continuous_const.sub continuous_id)).smul
      f.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← torusHeatKernel_convolution_eq_heatFlow hr hf (isRepresentedBy_torusContinuousTestDual f) x,
    real_inner_comm v _, ← integral_inner hIntegrable]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change inner ℝ v (torusHeatKernel r (x - y) • f y) =
    inner ℝ (f y) (torusHeatSmoothingTest hr x v y)
  rw [torusHeatSmoothingTest_apply, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm (f y) v]

/-- The dyadic radius `S / 2 ^ (n + 1)`. -/
@[expose] noncomputable def cylindricalDyadicRadius (S : ℝ) (n : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ (n + 1) * S

/-- The closed band `[r n, 2 r n] × [0, T]`. -/
@[expose] noncomputable def cylindricalDyadicBand (S T : ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  Icc (cylindricalDyadicRadius S n) (2 * cylindricalDyadicRadius S n) ×ˢ Icc (0 : ℝ) T

theorem cylindricalDyadicRadius_pos {S : ℝ} (hS : 0 < S) (n : ℕ) :
    0 < cylindricalDyadicRadius S n := by
  unfold cylindricalDyadicRadius
  positivity

theorem two_mul_cylindricalDyadicRadius (S : ℝ) (n : ℕ) :
    2 * cylindricalDyadicRadius S n = (2 : ℝ)⁻¹ ^ n * S := by
  simp only [cylindricalDyadicRadius, pow_succ]
  ring

theorem two_mul_cylindricalDyadicRadius_le {S : ℝ} (hS : 0 < S) (n : ℕ) :
    2 * cylindricalDyadicRadius S n ≤ S := by
  rw [two_mul_cylindricalDyadicRadius]
  exact mul_le_of_le_one_left hS.le (pow_le_one₀ (by norm_num) (by norm_num))

private theorem tendsto_cylindricalDyadicRadius (S : ℝ) :
    Tendsto (cylindricalDyadicRadius S) atTop (𝓝 0) := by
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    (by norm_num : (2 : ℝ)⁻¹ < 1)).comp (tendsto_add_atTop_nat 1)).mul_const S
  rw [zero_mul] at h
  exact h

/-- Exact coverage of the rectangle by the closed dyadic bands. -/
theorem Ioc_prod_Icc_eq_iUnion_cylindricalDyadicBand {S : ℝ} (hS : 0 < S) (T : ℝ) :
    Ioc 0 S ×ˢ Icc 0 T = ⋃ n, cylindricalDyadicBand S T n := by
  classical
  ext ⟨s, t⟩
  simp only [mem_prod, mem_iUnion, mem_Ioc, mem_Icc, cylindricalDyadicBand]
  constructor
  · rintro ⟨⟨hs0, hsS⟩, ht⟩
    have hex : ∃ n, cylindricalDyadicRadius S n ≤ s :=
      ((tendsto_cylindricalDyadicRadius S).eventually (gt_mem_nhds hs0)).exists.imp
        fun _ h => h.le
    obtain ⟨m, hm, hmin⟩ : ∃ m, cylindricalDyadicRadius S m ≤ s ∧
        ∀ k < m, ¬ cylindricalDyadicRadius S k ≤ s :=
      ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
    refine ⟨m, ⟨hm, ?_⟩, ht⟩
    cases m with
    | zero =>
      simpa only [two_mul_cylindricalDyadicRadius, pow_zero, one_mul] using hsS
    | succ k =>
      have hk := not_le.1 (hmin k (Nat.lt_succ_self k))
      rw [two_mul_cylindricalDyadicRadius]
      exact hk.le
  · rintro ⟨n, ⟨h1, h2⟩, ht⟩
    exact ⟨⟨(cylindricalDyadicRadius_pos hS n).trans_le h1,
      h2.trans (two_mul_cylindricalDyadicRadius_le hS n)⟩, ht⟩

/-- The geometric sum of the band bounds. -/
theorem tsum_cylindricalDyadicRadius_rpow {S α : ℝ} (hα : 0 < α) (B : ℝ≥0∞) :
    ∑' n : ℕ, B * ENNReal.ofReal (cylindricalDyadicRadius S n) ^ α =
      B * ENNReal.ofReal S ^ α * ((2 : ℝ≥0∞) ^ (-α) * (1 - (2 : ℝ≥0∞) ^ (-α))⁻¹) := by
  set q : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (-α) with hqdef
  have hComm (b : ℝ≥0∞) (n : ℕ) (x : ℝ) : (b ^ n) ^ x = (b ^ x) ^ n := by
    rw [← ENNReal.rpow_natCast_mul, mul_comm (n : ℝ) x, ENNReal.rpow_mul_natCast]
  have hq : ((2 : ℝ≥0∞)⁻¹) ^ α = q := by
    rw [hqdef, ENNReal.rpow_neg, ← ENNReal.inv_rpow]
  have hterm (n : ℕ) :
      ENNReal.ofReal (cylindricalDyadicRadius S n) ^ α = ENNReal.ofReal S ^ α * q ^ (n + 1) := by
    have h1 : ENNReal.ofReal (cylindricalDyadicRadius S n) =
        (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * ENNReal.ofReal S := by
      rw [cylindricalDyadicRadius, ENNReal.ofReal_mul (pow_nonneg (by norm_num) _),
        ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2⁻¹),
        ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
    rw [h1, ENNReal.mul_rpow_of_nonneg _ _ hα.le, hComm, hq, mul_comm]
  calc
    _ = ∑' n : ℕ, (B * ENNReal.ofReal S ^ α) * (q * q ^ n) :=
      tsum_congr fun n => by rw [hterm]; ring
    _ = (B * ENNReal.ofReal S ^ α) * (q * ∑' n : ℕ, q ^ n) := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ = _ := by rw [ENNReal.tsum_geometric]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- Dyadic aggregation: moment bounds `B * ofReal (r n) ^ α` for the suprema over the closed
bands `[r n, 2 r n] × [0, T]` give measurability and a moment bound for the supremum over
`Ioc 0 S ×ˢ Icc 0 T`, with the exact geometric factor `2 ^ (-α) * (1 - 2 ^ (-α))⁻¹`. -/
theorem eLpNorm_iSup_dyadic_bands_le {E : Type*} [ENorm E] {V : ℝ × ℝ → Ω → E}
    {p α S : ℝ} (hp : 1 ≤ p) (hS : 0 < S) (T : ℝ) (hα : 0 < α) (B : ℝ≥0∞)
    (hmeas : ∀ n, AEStronglyMeasurable
      (fun ω => ⨆ x ∈ cylindricalDyadicBand S T n, ‖V x ω‖ₑ) P)
    (hB : ∀ n, eLpNorm (fun ω => ⨆ x ∈ cylindricalDyadicBand S T n, ‖V x ω‖ₑ)
      (ENNReal.ofReal p) P ≤ B * ENNReal.ofReal (cylindricalDyadicRadius S n) ^ α) :
    AEStronglyMeasurable (fun ω => ⨆ x ∈ Ioc 0 S ×ˢ Icc 0 T, ‖V x ω‖ₑ) P ∧
      eLpNorm (fun ω => ⨆ x ∈ Ioc 0 S ×ˢ Icc 0 T, ‖V x ω‖ₑ) (ENNReal.ofReal p) P ≤
        B * ENNReal.ofReal S ^ α * ((2 : ℝ≥0∞) ^ (-α) * (1 - (2 : ℝ≥0∞) ^ (-α))⁻¹) := by
  let Mk (n : ℕ) : Ω → ℝ≥0∞ := (hmeas n).mk _
  have hMk (n : ℕ) : Measurable (Mk n) := (hmeas n).stronglyMeasurable_mk.measurable
  have hae : ∀ᵐ ω ∂P, ∀ n, (⨆ x ∈ cylindricalDyadicBand S T n, ‖V x ω‖ₑ) = Mk n ω :=
    ae_all_iff.2 fun n => (hmeas n).ae_eq_mk
  have hcover := Ioc_prod_Icc_eq_iUnion_cylindricalDyadicBand hS T
  have hsup (ω : Ω) : (⨆ x ∈ Ioc 0 S ×ˢ Icc 0 T, ‖V x ω‖ₑ) =
      ⨆ n, ⨆ x ∈ cylindricalDyadicBand S T n, ‖V x ω‖ₑ := by
    refine le_antisymm (iSup_le fun x => iSup_le fun hx => ?_)
      (iSup_le fun n => iSup_le fun x => iSup_le fun hx => ?_)
    · rw [hcover, mem_iUnion] at hx
      obtain ⟨n, hn⟩ := hx
      exact le_iSup_of_le n (le_iSup₂_of_le x hn le_rfl)
    · exact le_iSup₂_of_le x (by rw [hcover]; exact mem_iUnion.2 ⟨n, hx⟩) le_rfl
  have hTm : Measurable (fun ω => ⨆ n, Mk n ω) := Measurable.iSup hMk
  have hT : AEStronglyMeasurable (fun ω => ⨆ x ∈ Ioc 0 S ×ˢ Icc 0 T, ‖V x ω‖ₑ) P := by
    refine hTm.aestronglyMeasurable.congr ?_
    filter_upwards [hae] with ω hω
    rw [hsup ω]
    exact iSup_congr fun n => (hω n).symm
  have hbk (n : ℕ) : eLpNorm (Mk n) (ENNReal.ofReal p) P ≤
      B * ENNReal.ofReal (cylindricalDyadicRadius S n) ^ α :=
    (eLpNorm_congr_ae (hmeas n).ae_eq_mk.symm).le.trans (hB n)
  have hsum : eLpNorm (fun ω => ∑' n, Mk n ω) (ENNReal.ofReal p) P ≤
      ∑' n, B * ENNReal.ofReal (cylindricalDyadicRadius S n) ^ α := by
    have h := eLpNorm_tsum_weighted_iSup_ennreal_le (P := P) (ι := fun _ => Unit)
      (D := fun n _ => Mk n) (fun n _ => hMk n) hp (fun _ => 1)
      (fun n => B * ENNReal.ofReal (cylindricalDyadicRadius S n) ^ α)
      (fun _ => ENNReal.one_ne_top) (fun n _ => hbk n)
    simpa only [iSup_unique, one_mul, Fintype.card_unit, Nat.cast_one, ENNReal.one_rpow] using h
  refine ⟨hT, ?_⟩
  calc
    _ ≤ eLpNorm (fun ω => ∑' n, Mk n ω) (ENNReal.ofReal p) P := by
      refine eLpNorm_mono_enorm_ae hT ?_
      filter_upwards [hae] with ω hω
      simp only [enorm_eq_self]
      rw [hsup ω]
      exact iSup_le fun n => (hω n).le.trans (le_tsum (fun k => Mk k ω) n)
    _ ≤ _ := hsum
    _ = _ := tsum_cylindricalDyadicRadius_rpow hα B

section FlatHeatIncrement

/-! ### Flat heat increments in the smoothing time

For `a ≤ b` the row increment `p_b(x - ·) - p_a(x - ·)` is the time integral of the flat Laplacian
of the row (`hasDerivAt_torusHeatKernel_eq_flatLap`). The `L¹` bound of the Laplacian row
(`exists_integral_abs_flatLap_torusHeatKernel_le_inv_internal`) and Fubini on the compact window
`[a, b]` give an `L¹` increment bound. The `L²` bound follows from the uniform `C / t` kernel bound.
-/

private theorem torusPartial_reflect_row (f : Torus2 → ℝ) (j : Fin 2) (x y : Torus2) :
    torusPartial j (fun z => f (x - z)) y = -torusPartial j f (x - y) := by
  have heq : (fun t : ℝ => f (x - (y + Pi.single j (t : AddCircle (2 * Real.pi))))) =
      (fun t : ℝ => f (x - y + Pi.single j ((-t : ℝ) : AddCircle (2 * Real.pi)))) := by
    funext t
    simp only [AddCircle.coe_neg, Pi.single_neg]
    congr 1
    abel
  unfold torusPartial
  rw [heq]
  simpa only [neg_zero] using
    deriv_comp_neg (fun t : ℝ => f (x - y + Pi.single j (t : AddCircle (2 * Real.pi)))) 0

private theorem flatLap_reflect_row (f : Torus2 → ℝ) (x y : Torus2) :
    flatLap (fun z => f (x - z)) y = flatLap f (x - y) := by
  unfold flatLap
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show torusPartial j (fun z => f (x - z)) =
      -(fun z => torusPartial j f (x - z)) from
    funext (fun z => torusPartial_reflect_row f j x z)]
  rw [show torusPartial j (-(fun z => torusPartial j f (x - z))) y =
      -torusPartial j (fun z => torusPartial j f (x - z)) y from by
    unfold torusPartial
    change deriv (-(fun t : ℝ => torusPartial j f (x - (y + Pi.single j
      (t : AddCircle (2 * Real.pi)))))) 0 = _
    exact deriv.neg]
  rw [torusPartial_reflect_row, neg_neg]

private theorem continuousOn_of_torusLift_row {F : Type*} [TopologicalSpace F]
    {I : Set ℝ} {f : ℝ × Torus2 → F}
    (hf : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => f (q.1, torusProj q.2)) (I ×ˢ univ)) :
    ContinuousOn f (I ×ˢ univ) := by
  have hπ : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) torusProj) :=
    IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap
  rw [continuousOn_iff_continuous_domRestrict]
  exact (hπ.restrictPreimage (I ×ˢ univ)).continuous_comp_iff.mp
    (continuousOn_iff_continuous_domRestrict.mp hf)

private theorem hasDerivAt_torusHeatKernel_time_row {t : ℝ} (ht : 0 < t) (y : Fin 2 → ℝ) :
    HasDerivAt (fun s => torusHeatKernel s (torusProj y))
      (fderiv ℝ (fun q : ℝ × (Fin 2 → ℝ) => torusHeatKernel q.1 (torusProj q.2)) (t, y)
        (1, 0)) t := by
  have h := (contDiffOn_torusHeatKernel_lift.differentiableOn (by simp) (t, y)
    ⟨ht, mem_univ _⟩).differentiableAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
      ⟨ht, mem_univ _⟩)
  have hcurve : HasDerivAt (fun v : ℝ => (v, y)) ((1 : ℝ), (0 : Fin 2 → ℝ)) t :=
    HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t y)
  exact h.hasFDerivAt.comp_hasDerivAt t hcurve

private theorem continuousOn_deriv_torusHeatKernel_time_row :
    ContinuousOn (fun q : ℝ × Torus2 => deriv (fun s => torusHeatKernel s q.2) q.1)
      (Ioi (0 : ℝ) ×ˢ univ) := by
  apply continuousOn_of_torusLift_row
  have h := contDiffOn_torusHeatKernel_lift.continuousOn_fderiv_of_isOpen
    (isOpen_Ioi.prod isOpen_univ) (by simp)
  refine (h.clm_apply (continuousOn_const (c := ((1, 0) : ℝ × (Fin 2 → ℝ))))).congr ?_
  intro q hq
  exact (hasDerivAt_torusHeatKernel_time_row hq.1 q.2).deriv

private theorem hasDerivAt_torusHeatKernel_row {s : ℝ} (hs : 0 < s) (x y : Torus2) :
    HasDerivAt (fun s => torusHeatKernel s (x - y))
      (flatLap (fun z => torusHeatKernel s (x - z)) y) s := by
  have h := flatLap_reflect_row (torusHeatKernel s) x y
  rw [h]
  exact hasDerivAt_torusHeatKernel_eq_flatLap hs (x - y)

private theorem continuousOn_flatLap_torusHeatKernel_row (x : Torus2) :
    ContinuousOn (fun q : ℝ × Torus2 => flatLap (fun z => torusHeatKernel q.1 (x - z)) q.2)
      (Ioi (0 : ℝ) ×ˢ univ) := by
  have hshift : Continuous (fun q : ℝ × Torus2 => (q.1, x - q.2)) :=
    continuous_fst.prodMk (continuous_const.sub continuous_snd)
  have hmaps : MapsTo (fun q : ℝ × Torus2 => (q.1, x - q.2))
      (Ioi (0 : ℝ) ×ˢ univ) (Ioi (0 : ℝ) ×ˢ univ) :=
    fun q hq => ⟨hq.1, mem_univ _⟩
  refine (continuousOn_deriv_torusHeatKernel_time_row.comp hshift.continuousOn hmaps).congr ?_
  intro q hq
  exact (hasDerivAt_torusHeatKernel_row hq.1 x q.2).deriv.symm

private theorem continuousOn_flatLap_torusHeatKernel_row_time {a b : ℝ} (ha : 0 < a)
    (x y : Torus2) :
    ContinuousOn (fun s : ℝ => flatLap (fun z => torusHeatKernel s (x - z)) y) (Icc a b) := by
  have hcurve : Continuous (fun s : ℝ => (s, y)) := continuous_id.prodMk continuous_const
  have hmaps : MapsTo (fun s : ℝ => (s, y)) (Icc a b) (Ioi (0 : ℝ) ×ˢ univ) :=
    fun _ hs => ⟨ha.trans_le hs.1, mem_univ _⟩
  have h := (continuousOn_flatLap_torusHeatKernel_row x).comp hcurve.continuousOn hmaps
  simpa only [Function.comp_def] using h

private theorem torusHeatKernel_sub_eq_intervalIntegral_flatLap {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (x y : Torus2) :
    torusHeatKernel b (x - y) - torusHeatKernel a (x - y) =
      ∫ s in a..b, flatLap (fun z => torusHeatKernel s (x - z)) y := by
  have hderiv : ∀ s ∈ uIcc a b, HasDerivAt (fun s => torusHeatKernel s (x - y))
      (flatLap (fun z => torusHeatKernel s (x - z)) y) s := fun s hs => by
    rw [uIcc_of_le hab] at hs
    exact hasDerivAt_torusHeatKernel_row (ha.trans_le hs.1) x y
  have hint : IntervalIntegrable (fun s => flatLap (fun z => torusHeatKernel s (x - z)) y)
      volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact continuousOn_flatLap_torusHeatKernel_row_time ha x y
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm

private theorem integrable_abs_flatLap_torusHeatKernel_row_prod {a b : ℝ} (ha : 0 < a)
    (x : Torus2) :
    Integrable (fun q : ℝ × Torus2 => |flatLap (fun z => torusHeatKernel q.1 (x - z)) q.2|)
      (((volume : Measure ℝ).restrict (Icc a b)).prod (volume : Measure Torus2)) := by
  have hsub : Icc a b ⊆ Ioi (0 : ℝ) := fun _ hs => ha.trans_le hs.1
  have hcont : ContinuousOn
      (fun q : ℝ × Torus2 => |flatLap (fun z => torusHeatKernel q.1 (x - z)) q.2|)
      (Icc a b ×ˢ univ) :=
    ((continuousOn_flatLap_torusHeatKernel_row x).mono (prod_mono hsub subset_rfl)).abs
  rw [Measure.restrict_prod_eq_prod_univ]
  exact hcont.integrableOn_compact (μ := (volume : Measure ℝ).prod (volume : Measure Torus2))
    (isCompact_Icc.prod isCompact_univ)

/-- `L¹` increment of the flat heat row in the smoothing time: for `0 < a ≤ b`,
`∫ |p_b(x - y) - p_a(x - y)| dy ≤ C (b - a) / a`, with `C` independent of `a, b, x`. -/
theorem exists_integral_abs_torusHeatKernel_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℝ}, 0 < a → a ≤ b → ∀ x : Torus2,
      (∫ y, |torusHeatKernel b (x - y) - torusHeatKernel a (x - y)|) ≤ C * (b - a) / a := by
  obtain ⟨C, hC, hRow⟩ := Proofs.exists_integral_abs_flatLap_torusHeatKernel_le_inv_internal
  refine ⟨C, hC, fun {a b} ha hab x => ?_⟩
  have hb : 0 < b := ha.trans_le hab
  let L : ℝ → Torus2 → ℝ := fun s y => flatLap (fun z => torusHeatKernel s (x - z)) y
  have hFTC (y : Torus2) : torusHeatKernel b (x - y) - torusHeatKernel a (x - y) =
      ∫ s in a..b, L s y := torusHeatKernel_sub_eq_intervalIntegral_flatLap ha hab x y
  have hpt (y : Torus2) : |torusHeatKernel b (x - y) - torusHeatKernel a (x - y)| ≤
      ∫ s in Icc a b, |L s y| := by
    rw [hFTC y]
    calc
      _ ≤ ∫ s in a..b, |L s y| := intervalIntegral.abs_integral_le_integral_abs hab
      _ = _ := by rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  let ν : Measure Torus2 := volume
  have hprod : Integrable (Function.uncurry (fun s y => |L s y|)) (μ.prod ν) :=
    integrable_abs_flatLap_torusHeatKernel_row_prod ha x
  have hlhs : Integrable (fun y : Torus2 =>
      |torusHeatKernel b (x - y) - torusHeatKernel a (x - y)|) :=
    (((continuous_torusHeatKernel hb).comp (continuous_const.sub continuous_id)).sub
      ((continuous_torusHeatKernel ha).comp (continuous_const.sub continuous_id))).abs
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  calc
    _ ≤ ∫ y, ∫ s in Icc a b, |L s y| := integral_mono hlhs hprod.integral_prod_right hpt
    _ = ∫ s in Icc a b, ∫ y, |L s y| := (integral_integral_swap (μ := μ) (ν := ν) hprod).symm
    _ ≤ ∫ _s in Icc a b, C / a :=
      setIntegral_mono_on hprod.integral_prod_left (integrable_const _) measurableSet_Icc
        (fun s hs => (hRow s (ha.trans_le hs.1) x).2.trans
          (div_le_div_of_nonneg_left hC.le ha hs.1))
    _ = C * (b - a) / a := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hab]
      ring

/-- `L¹` increment of the flat heat row for two smoothing times in `[R, ∞)`. -/
theorem exists_integral_abs_torusHeatKernel_sub_le_abs :
    ∃ C : ℝ, 0 < C ∧ ∀ {R r r' : ℝ}, 0 < R → R ≤ r → R ≤ r' → ∀ x : Torus2,
      (∫ y, |torusHeatKernel r (x - y) - torusHeatKernel r' (x - y)|) ≤ C * (|r - r'| / R) := by
  obtain ⟨C, hC, h⟩ := exists_integral_abs_torusHeatKernel_sub_le
  refine ⟨C, hC, fun {R r r'} hR hr hr' x => ?_⟩
  rcases le_total r r' with hrr | hrr
  · have h1 := h (hR.trans_le hr) hrr x
    simp_rw [abs_sub_comm (torusHeatKernel r _)]
    rw [abs_sub_comm r r', abs_of_nonneg (sub_nonneg.2 hrr)]
    refine h1.trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (sub_nonneg.2 hrr) hR hr) hC.le
  · have h1 := h (hR.trans_le hr') hrr x
    rw [abs_of_nonneg (sub_nonneg.2 hrr)]
    refine h1.trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (sub_nonneg.2 hrr) hR hr') hC.le

/-- Flat heat test increment in `L¹`: for smoothing times `r, r' ∈ [R, 2R]`,
`∫ ‖p_r(x - y) v - p_{r'}(x - y) v‖ dy ≤ C (|r - r'| / R) ‖v‖`. -/
theorem exists_integral_norm_torusHeatKernel_smul_sub_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ C : ℝ, 0 < C ∧ ∀ {R r r' : ℝ}, 0 < R → R ≤ r → r ≤ 2 * R → R ≤ r' → r' ≤ 2 * R →
      ∀ (x : Torus2) (v : E),
        (∫ y, ‖torusHeatKernel r (x - y) • v - torusHeatKernel r' (x - y) • v‖) ≤
          C * (|r - r'| / R) * ‖v‖ := by
  obtain ⟨C, hC, h⟩ := exists_integral_abs_torusHeatKernel_sub_le_abs
  refine ⟨C, hC, fun {R r r'} hR hr _ hr' _ x v => ?_⟩
  simp_rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (h hR hr hr' x) (norm_nonneg _)

/-- Flat heat test increment in `L²`: for smoothing times `r, r' ∈ [R, 2R]` with `2R ≤ 1`,
`∫ ‖p_r(x - y) v - p_{r'}(x - y) v‖² dy ≤ C (|r - r'| / R²) ‖v‖²`. -/
theorem exists_integral_norm_sq_torusHeatKernel_smul_sub_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ C : ℝ, 0 < C ∧ ∀ {R r r' : ℝ}, 0 < R → 2 * R ≤ 1 → R ≤ r → r ≤ 2 * R →
      R ≤ r' → r' ≤ 2 * R → ∀ (x : Torus2) (v : E),
        (∫ y, ‖torusHeatKernel r (x - y) • v - torusHeatKernel r' (x - y) • v‖ ^ 2) ≤
          C * (|r - r'| / R ^ 2) * ‖v‖ ^ 2 := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_integral_abs_torusHeatKernel_sub_le_abs
  obtain ⟨C₂, hC₂, hSup⟩ := exists_torusHeatKernel_le_div_of_le_one
  refine ⟨2 * C₂ * C₁, by positivity, fun {R r r'} hR h2R hr hr2 hr' hr'2 x v => ?_⟩
  have hr0 : 0 < r := hR.trans_le hr
  have hr'0 : 0 < r' := hR.trans_le hr'
  have hK (s : ℝ) (hs : R ≤ s) (hs2 : s ≤ 2 * R) (z : Torus2) :
      torusHeatKernel s z ≤ C₂ / R := by
    have hs0 : 0 < s := hR.trans_le hs
    exact (hSup hs0 (hs2.trans h2R) z).trans
      (div_le_div_of_nonneg_left (by linarith) hR hs)
  have hd (y : Torus2) : |torusHeatKernel r (x - y) - torusHeatKernel r' (x - y)| ≤
      2 * C₂ / R := by
    have p1 := torusHeatKernel_pos hr0 (x - y)
    have p2 := torusHeatKernel_pos hr'0 (x - y)
    have k1 := hK r hr hr2 (x - y)
    have k2 := hK r' hr' hr'2 (x - y)
    have h2 : 2 * C₂ / R = C₂ / R + C₂ / R := by ring
    rw [abs_le]
    refine ⟨?_, ?_⟩ <;> linarith
  have hcont : Continuous (fun y : Torus2 =>
      |torusHeatKernel r (x - y) - torusHeatKernel r' (x - y)|) :=
    (((continuous_torusHeatKernel hr0).comp (continuous_const.sub continuous_id)).sub
      ((continuous_torusHeatKernel hr'0).comp (continuous_const.sub continuous_id))).abs
  have hi1 : Integrable (fun y : Torus2 =>
      |torusHeatKernel r (x - y) - torusHeatKernel r' (x - y)|) :=
    hcont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi2 : Integrable (fun y : Torus2 =>
      |torusHeatKernel r (x - y) - torusHeatKernel r' (x - y)| ^ 2) :=
    (hcont.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp_rw [← sub_smul, norm_smul, Real.norm_eq_abs, mul_pow]
  rw [integral_mul_const]
  have hmain : (∫ y, |torusHeatKernel r (x - y) - torusHeatKernel r' (x - y)| ^ 2) ≤
      2 * C₂ * C₁ * (|r - r'| / R ^ 2) := by
    calc
      _ ≤ ∫ y, (2 * C₂ / R) *
          |torusHeatKernel r (x - y) - torusHeatKernel r' (x - y)| :=
        integral_mono hi2 (hi1.const_mul _) (fun y => by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hd y) (abs_nonneg _))
      _ = (2 * C₂ / R) * ∫ y, |torusHeatKernel r (x - y) - torusHeatKernel r' (x - y)| :=
        integral_const_mul _ _
      _ ≤ (2 * C₂ / R) * (C₁ * (|r - r'| / R)) :=
        mul_le_mul_of_nonneg_left (h₁ hR hr hr' x) (by positivity)
      _ = _ := by
        field_simp
  exact mul_le_mul_of_nonneg_right hmain (sq_nonneg _)

end FlatHeatIncrement

end YangMillsGlobal

end
