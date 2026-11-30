/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalKernelVectorVersion

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Kernel parameter and upper cutoff estimates

The difference of two cutoff rows splits into the row difference on
their overlap and the longer row on the additional time strip. The
actual volume of each strip enters the deterministic `L²` bound.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace YangMillsGlobal

variable {Y : Type*} [NormedAddCommGroup Y]

private theorem volume_timeStrip (r t : ℝ) :
    (volume : Measure (ℝ × Torus2)) (Prod.fst ⁻¹' Ioc r t) =
      ENNReal.ofReal (t - r) * (volume : Measure Torus2) univ := by
  have h : (Prod.fst ⁻¹' Ioc r t : Set (ℝ × Torus2)) = Ioc r t ×ˢ univ := by
    ext z
    simp
  rw [h, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]

private theorem eLpNorm_indicator_timeStrip_le {H : ℝ × Torus2 → Y}
    (hH : AEStronglyMeasurable H volume) (r t : ℝ) (C : ℝ≥0)
    (hC : ∀ᵐ z ∂volume, z ∈ (Prod.fst ⁻¹' Ioc r t : Set (ℝ × Torus2)) → ‖H z‖ ≤ C) :
    eLpNorm ((Prod.fst ⁻¹' Ioc r t).indicator H) 2 (volume : Measure (ℝ × Torus2)) ≤
      (C : ℝ≥0∞) * (ENNReal.ofReal (t - r) * (volume : Measure Torus2) univ) ^ (1 / 2 : ℝ) := by
  let A : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc r t
  have hA : MeasurableSet A := measurableSet_Ioc.preimage measurable_fst
  calc
    _ ≤ eLpNorm (A.indicator (fun _ => (C : ℝ))) 2 volume := by
      apply eLpNorm_mono_ae_real (hH.indicator hA)
      filter_upwards [hC] with z hz
      by_cases ha : z ∈ A
      · rw [indicator_of_mem ha, indicator_of_mem ha]
        exact hz ha
      · rw [indicator_of_notMem ha, indicator_of_notMem ha, norm_zero]
    _ = _ := by
      have hC' : ‖(C : ℝ)‖ₑ = (C : ℝ≥0∞) := by
        simpa only [ENNReal.ofReal_coe_nnreal] using
          (Real.enorm_eq_ofReal (show 0 ≤ (C : ℝ) from C.2))
      rw [eLpNorm_indicator_const hA.nullMeasurableSet (by norm_num) (by simp),
        ENNReal.toReal_ofNat]
      exact congrArg₂ (· * ·) hC' (congrArg (· ^ (1 / 2 : ℝ)) (volume_timeStrip r t))

variable [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

private theorem norm_adjoint_apply_basis_le (B : Y →L[ℝ] Y) (j : Fin (Module.finrank ℝ Y)) :
    ‖B.adjoint (stdOrthonormalBasis ℝ Y j)‖ ≤ ‖B‖ := by
  calc
    _ ≤ ‖B.adjoint‖ * ‖stdOrthonormalBasis ℝ Y j‖ := B.adjoint.le_opNorm _
    _ = _ := by rw [ContinuousLinearMap.adjoint.norm_map,
      (stdOrthonormalBasis ℝ Y).norm_eq_one j, mul_one]

/-- With ordered upper cutoffs, the overlap term is bounded by the
operator difference there and the extra strip by the longer kernel.
The distance is in the actual time-space `L²` space. -/
theorem edist_cylindricalKernelRowOn_le_add
    (K J : ℝ → Torus2 → Y →L[ℝ] Y) (j : Fin (Module.finrank ℝ Y)) {r s t : ℝ}
    (hrs : r ≤ s) (hst : s ≤ t) (B D : ℝ≥0)
    (f g : Lp Y 2 (volume : Measure (ℝ × Torus2)))
    (hf : f =ᵐ[volume] cylindricalKernelRowOn K j r t)
    (hg : g =ᵐ[volume] cylindricalKernelRowOn J j r s)
    (hB : ∀ z ∈ (Prod.fst ⁻¹' Ioc s t : Set (ℝ × Torus2)), ‖K z.1 z.2‖ ≤ B)
    (hD : ∀ z ∈ (Prod.fst ⁻¹' Ioc r s : Set (ℝ × Torus2)), ‖K z.1 z.2 - J z.1 z.2‖ ≤ D) :
    edist f g ≤
      (D : ℝ≥0∞) * (ENNReal.ofReal (s - r) * (volume : Measure Torus2) univ) ^ (1 / 2 : ℝ) +
        (B : ℝ≥0∞) * (ENNReal.ofReal (t - s) * (volume : Measure Torus2) univ) ^ (1 / 2 : ℝ) := by
  let μ : Measure (ℝ × Torus2) := volume
  let H : (ℝ × Torus2) → Y := (f - g : Lp Y 2 μ)
  let A : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc r s
  let E : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc s t
  let Q : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc r t
  let k := cylindricalKernelRow K j
  let l := cylindricalKernelRow J j
  have hH : H =ᵐ[μ] fun z => Q.indicator k z - A.indicator l z := by
    filter_upwards [Lp.coeFn_sub f g, hf, hg] with z hz hfz hgz
    rw [show H z = (f - g : Lp Y 2 μ) z from rfl, hz, Pi.sub_apply, hfz, hgz]
    rfl
  have hA_E {z : ℝ × Torus2} (hz : z ∈ A) : z ∉ E := fun he => he.1.not_ge hz.2
  have hE_Q {z : ℝ × Torus2} (hz : z ∈ E) : z ∈ Q := ⟨hrs.trans_lt hz.1, hz.2⟩
  have hSplit : H =ᵐ[μ] A.indicator H + E.indicator H := by
    filter_upwards [hH] with z hz
    rw [Pi.add_apply]
    by_cases ha : z ∈ A
    · rw [indicator_of_mem ha, indicator_of_notMem (hA_E ha), add_zero]
    · by_cases he : z ∈ E
      · rw [indicator_of_notMem ha, indicator_of_mem he, zero_add]
      · have hq : z ∉ Q := fun hq =>
          he ⟨lt_of_not_ge fun hle => ha ⟨hq.1, hle⟩, hq.2⟩
        rw [indicator_of_notMem ha, indicator_of_notMem he, add_zero, hz,
          indicator_of_notMem hq, indicator_of_notMem ha, sub_zero]
  have haBound : ∀ᵐ z ∂μ, z ∈ A → ‖H z‖ ≤ D := by
    filter_upwards [hH] with z hz ha
    have hq : z ∈ Q := ⟨ha.1, ha.2.trans hst⟩
    rw [hz, indicator_of_mem hq, indicator_of_mem ha]
    have he : k z - l z = (K z.1 z.2 - J z.1 z.2).adjoint (stdOrthonormalBasis ℝ Y j) := by
      unfold k l
      rw [cylindricalKernelRow_eq_adjoint, cylindricalKernelRow_eq_adjoint, map_sub,
        sub_apply]
    rw [he]
    exact (norm_adjoint_apply_basis_le _ j).trans (hD z ha)
  have heBound : ∀ᵐ z ∂μ, z ∈ E → ‖H z‖ ≤ B := by
    filter_upwards [hH] with z hz he
    have ha : z ∉ A := fun ha => hA_E ha he
    rw [hz, indicator_of_mem (hE_Q he), indicator_of_notMem ha, sub_zero]
    change ‖cylindricalKernelRow K j z‖ ≤ _
    rw [cylindricalKernelRow_eq_adjoint]
    exact (norm_adjoint_apply_basis_le _ j).trans (hB z he)
  calc
    edist f g = eLpNorm H 2 μ := by
      rw [Lp.edist_def]
      exact eLpNorm_congr_ae (Lp.coeFn_sub _ _).symm
    _ = eLpNorm (A.indicator H + E.indicator H) 2 μ := eLpNorm_congr_ae hSplit
    _ ≤ eLpNorm (A.indicator H) 2 μ + eLpNorm (E.indicator H) 2 μ :=
      eLpNorm_add_le (by norm_num)
    _ ≤ _ := add_le_add
      (eLpNorm_indicator_timeStrip_le (Lp.aestronglyMeasurable (f - g)) r s D haBound)
      (eLpNorm_indicator_timeStrip_le (Lp.aestronglyMeasurable (f - g)) s t B heBound)

/-- Uniform operator Lipschitz variation on the overlap and a Lipschitz
upper cutoff give half-Hölder deterministic rows on the compact
parameter interval. -/
theorem exists_holderWith_cylindricalKernelParameterRows
    {a b r T : ℝ} (u : Icc a b → Icc r T)
    (K : Icc a b → ℝ → Torus2 → Y →L[ℝ] Y)
    (F : Icc a b → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    (A B L : ℝ≥0) (hu : LipschitzWith A u)
    (hF : ∀ x j, (F x j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (K x) j r (u x))
    (hB : ∀ x z, z ∈ (Prod.fst ⁻¹' Ioc r (u x : ℝ) : Set (ℝ × Torus2)) → ‖K x z.1 z.2‖ ≤ B)
    (hL : ∀ x y z, z ∈ (Prod.fst ⁻¹' Ioc r (min (u x : ℝ) (u y : ℝ)) : Set (ℝ × Torus2)) →
      ‖K x z.1 z.2 - K y z.1 z.2‖ ≤ (L : ℝ) * dist x y) :
    ∃ C : ℝ≥0, ∀ j, HolderWith C (1 / 2) (fun x => F x j) := by
  let ν := (volume : Measure Torus2) univ
  let S := (ENNReal.ofReal (T - r) * ν) ^ (1 / 2 : ℝ)
  let R := ENNReal.ofReal (b - a) ^ (1 / 2 : ℝ)
  let U := ((A : ℝ≥0∞) * ν) ^ (1 / 2 : ℝ)
  let c := (L : ℝ≥0∞) * R * S + (B : ℝ≥0∞) * U
  have hν : ν ≠ ∞ := measure_ne_top _ _
  have hhalf : 0 ≤ (1 / 2 : ℝ) := by norm_num
  have hS : S ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg hhalf
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hν)).ne
  have hR : R ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg hhalf ENNReal.ofReal_ne_top).ne
  have hU : U ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg hhalf
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hν)).ne
  have hc : c ≠ ∞ := ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hR) hS,
      ENNReal.mul_ne_top ENNReal.coe_ne_top hU⟩
  have hd (x y : Icc a b) : edist x y ≤ edist x y ^ (1 / 2 : ℝ) * R := by
    have hwidth : edist x y ≤ ENNReal.ofReal (b - a) := by
      rw [edist_dist, Subtype.dist_eq, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal
        (abs_le.2 ⟨by linarith [x.2.1, y.2.2], by linarith [x.2.2, y.2.1]⟩)
    calc
      edist x y = edist x y ^ (1 / 2 : ℝ) * edist x y ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_add_of_nonneg (1 / 2) (1 / 2) hhalf hhalf,
          show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
      _ ≤ _ := mul_le_mul_right (ENNReal.rpow_le_rpow hwidth hhalf) _
  have horder (j : Fin (Module.finrank ℝ Y)) (x y : Icc a b) (hyx : (u y : ℝ) ≤ u x) :
      edist (F x j) (F y j) ≤ c * edist x y ^ (1 / 2 : ℝ) := by
    have hO : (ENNReal.ofReal ((u y : ℝ) - r) * ν) ^ (1 / 2 : ℝ) ≤ S :=
      ENNReal.rpow_le_rpow
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal (sub_le_sub_right (u y).2.2 r)) _) hhalf
    have hcut : ENNReal.ofReal ((u x : ℝ) - (u y : ℝ)) ≤ (A : ℝ≥0∞) * edist x y := by
      have he := hu x y
      rw [edist_dist (u x), Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hyx)] at he
      exact he
    have htail : (ENNReal.ofReal ((u x : ℝ) - (u y : ℝ)) * ν) ^ (1 / 2 : ℝ) ≤
        U * edist x y ^ (1 / 2 : ℝ) := by
      refine (ENNReal.rpow_le_rpow (mul_le_mul_left hcut ν) hhalf).trans_eq ?_
      rw [mul_right_comm (A : ℝ≥0∞), ENNReal.mul_rpow_of_nonneg _ _ hhalf]
    have hb' (z : ℝ × Torus2)
        (hz : z ∈ (Prod.fst ⁻¹' Ioc (u y : ℝ) (u x : ℝ) : Set (ℝ × Torus2))) :
        ‖K x z.1 z.2‖ ≤ B :=
      hB x z ⟨(u y).2.1.trans_lt hz.1, hz.2⟩
    have hl' (z : ℝ × Torus2)
        (hz : z ∈ (Prod.fst ⁻¹' Ioc r (u y : ℝ) : Set (ℝ × Torus2))) :
        ‖K x z.1 z.2 - K y z.1 z.2‖ ≤ (L * nndist x y : ℝ≥0) := by
      have hz' := hL x y z
      rw [min_eq_right hyx] at hz'
      simpa only [NNReal.coe_mul, coe_nndist] using hz' hz
    calc
      _ ≤ ((L : ℝ≥0∞) * edist x y) * (ENNReal.ofReal ((u y : ℝ) - r) * ν) ^ (1 / 2 : ℝ) +
          (B : ℝ≥0∞) * (ENNReal.ofReal ((u x : ℝ) - (u y : ℝ)) * ν) ^ (1 / 2 : ℝ) := by
        change edist (F x j : Lp Y 2 (volume : Measure (ℝ × Torus2)))
          (F y j : Lp Y 2 (volume : Measure (ℝ × Torus2))) ≤ _
        rw [edist_nndist x y, ← ENNReal.coe_mul]
        exact edist_cylindricalKernelRowOn_le_add (K x) (K y) j (u y).2.1 hyx
          B (L * nndist x y) _ _ (hF x j) (hF y j) hb' hl'
      _ ≤ ((L : ℝ≥0∞) * (edist x y ^ (1 / 2 : ℝ) * R)) * S +
          (B : ℝ≥0∞) * (U * edist x y ^ (1 / 2 : ℝ)) :=
        add_le_add (mul_le_mul' (mul_le_mul_right (hd x y) _) hO)
          (mul_le_mul_right htail _)
      _ = _ := by
        change _ = ((L : ℝ≥0∞) * R * S + (B : ℝ≥0∞) * U) * edist x y ^ (1 / 2 : ℝ)
        rw [add_mul]
        ac_rfl
  refine ⟨c.toNNReal, fun j x y => ?_⟩
  have hα : (((1 / 2 : ℝ≥0)) : ℝ) = (1 / 2 : ℝ) := by norm_num
  rw [ENNReal.coe_toNNReal hc, hα]
  rcases le_total (u y : ℝ) (u x : ℝ) with h | h
  · exact horder j x y h
  · simpa only [edist_comm] using horder j y x h

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {W : Ω → ℝ → TestDual Y} [IsProbabilityMeasure P]

/-- Under overlap Lipschitz bounds and a Lipschitz cutoff, the
parameterized frozen path integrals of kernels smooth on their
respective windows have a jointly measurable continuous modification. -/
theorem IsCylindricalWiener.exists_continuous_modification_noisePathIntegral_of_parameters
    [MeasurableSpace Y] [BorelSpace Y]
    (hW : IsCylindricalWiener 𝓕 P W) {a b : ℝ} (hab : a ≤ b) {r T : ℝ≥0}
    (u : Icc a b → Icc (r : ℝ) (T : ℝ))
    (K : Icc a b → ℝ → Torus2 → Y →L[ℝ] Y)
    (A B L : ℝ≥0) (hu : LipschitzWith A u)
    (hB : ∀ x z, z ∈ (Prod.fst ⁻¹' Ioc (r : ℝ) (u x : ℝ) : Set (ℝ × Torus2)) →
      ‖K x z.1 z.2‖ ≤ B)
    (hL : ∀ x y z,
      z ∈ (Prod.fst ⁻¹' Ioc (r : ℝ) (min (u x : ℝ) (u y : ℝ)) : Set (ℝ × Torus2)) →
      ‖K x z.1 z.2 - K y z.1 z.2‖ ≤ (L : ℝ) * dist x y)
    (hK : ∀ x, ∃ U : Set ℝ, IsOpen U ∧ Icc (r : ℝ) (u x : ℝ) ⊆ U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => K x z.1 (torusProj z.2))
        (U ×ˢ (univ : Set (Fin 2 → ℝ)))) :
    ∃ V : Icc a b × Ω → Y, Measurable V ∧
      (∀ ω, Continuous (fun x => V (x, ω))) ∧
      ∀ x, (fun ω => V (x, ω)) =ᵐ[P] fun ω => noisePathIntegral (W ω) (K x) r (u x) := by
  have hrepr (x : Icc a b) :
      ∃ G : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y,
        (∀ j, (G j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn (K x) j r (u x)) ∧
        (fun ω => noisePathIntegral (W ω) (K x) r (u x)) =ᵐ[P] hW.cylindricalVectorIntegral G := by
    obtain ⟨U, hU, hS, hSmooth⟩ := hK x
    let t : ℝ≥0 := ⟨u x, r.coe_nonneg.trans (u x).2.1⟩
    have hrt : r ≤ t := NNReal.coe_le_coe.mp (u x).2.1
    exact hW.exists_ae_noisePathIntegral_eq_cylindricalVectorIntegral
      (K := K x) hU hrt hS hSmooth
  choose F hF hpath using hrepr
  obtain ⟨C, hc⟩ := exists_holderWith_cylindricalKernelParameterRows u K F A B L hu hF hB hL
  obtain ⟨V, hm, hcont, he⟩ := hW.exists_continuous_modification_cylindricalVectorIntegral
    hab F (fun _ => C) (fun _ => 1 / 2) (fun _ => by norm_num) hc
  exact ⟨V, hm, hcont, fun x => (he x).trans (hpath x).symm⟩

end YangMillsGlobal
