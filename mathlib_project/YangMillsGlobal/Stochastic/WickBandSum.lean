/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.WickTimeHolder
import YangMillsGlobal.Stochastic.CylindricalDyadicIntegralConvergence
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Uniform cutoff bounds for the curvature Wick bands -/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal TensorProduct Topology

namespace YangMillsGlobal

private theorem ae_slab_and_time_sections_eq
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [SFinite P] {T : ℝ}
    {F G : ℝ → Torus2 → Ω → E}
    (hF : Measurable (fun z : (ℝ × Torus2) × Ω => F z.1.1 z.1.2 z.2))
    (hG : Measurable (fun z : (ℝ × Torus2) × Ω => G z.1.1 z.1.2 z.2))
    (hEq : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, (fun ω => F t x ω) =ᵐ[P] fun ω => G t x ω) :
    ∀ᵐ ω ∂P, ((fun z : ℝ × Torus2 => F z.1 z.2 ω) =ᵐ[
        (volume.restrict (Ioc (0 : ℝ) T)).prod (volume : Measure Torus2)]
        fun z => G z.1 z.2 ω) ∧
      ∀ᵐ x ∂(volume : Measure Torus2),
        (fun t => F t x ω) =ᵐ[volume.restrict (Ioc (0 : ℝ) T)] fun t => G t x ω := by
  let η : Measure ℝ := volume.restrict (Ioc (0 : ℝ) T)
  let μ := η.prod (volume : Measure Torus2)
  have hSet : MeasurableSet {z : (ℝ × Torus2) × Ω | F z.1.1 z.1.2 z.2 = G z.1.1 z.1.2 z.2} :=
    measurableSet_eq_fun hF hG
  have hAeSet : MeasurableSet {z : ℝ × Torus2 | ∀ᵐ ω ∂P, F z.1 z.2 ω = G z.1 z.2 ω} := by
    simp only [ae_iff]
    exact measurableSet_eq_fun (measurable_measure_prodMk_left (ν := P) hSet.compl) measurable_const
  have hProd : ∀ᵐ z ∂μ, ∀ᵐ ω ∂P, F z.1 z.2 ω = G z.1 z.2 ω := by
    apply (Measure.ae_prod_iff_ae_ae hAeSet).mpr
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := T))]
      with t ht
    exact ae_of_all _ fun x => hEq t ht x
  have hSwap : ∀ᵐ ω ∂P, ∀ᵐ z ∂μ, F z.1 z.2 ω = G z.1 z.2 ω :=
    (Measure.ae_ae_comm (p := fun (z : ℝ × Torus2) ω => F z.1 z.2 ω = G z.1 z.2 ω) hSet).mp hProd
  filter_upwards [hSwap] with ω hω
  refine ⟨hω, ?_⟩
  exact (Measure.ae_ae_comm (p := fun t x => F t x ω = G t x ω)
      (measurableSet_eq_fun (hF.comp (measurable_id.prodMk measurable_const))
        (hG.comp (measurable_id.prodMk measurable_const)))).mp (Measure.ae_ae_of_ae_prod hω)

private theorem timePrimitive_congr_ae_sections
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ}
    {f g : ℝ → Torus2 → E}
    (hSections : ∀ᵐ x ∂(volume : Measure Torus2),
      (fun t => f t x) =ᵐ[volume.restrict (Ioc (0 : ℝ) T)] fun t => g t x)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (fun x => ∫ s in (0 : ℝ)..t, f s x) =ᵐ[volume] fun x => ∫ s in (0 : ℝ)..t, g s x := by
  filter_upwards [hSections] with x hx
  rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
  exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hx)

/-- The primitives of two jointly measurable representatives agree almost surely for
every terminal time if the fields agree almost surely at each positive time and point. -/
theorem ae_timePrimitive_congr
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [SFinite P] {T : ℝ} {F G : ℝ → Torus2 → Ω → E}
    (hF : Measurable (fun z : (ℝ × Torus2) × Ω => F z.1.1 z.1.2 z.2))
    (hG : Measurable (fun z : (ℝ × Torus2) × Ω => G z.1.1 z.1.2 z.2))
    (hEq : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, (fun ω => F t x ω) =ᵐ[P] fun ω => G t x ω) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ) T,
      (fun x => ∫ s in (0 : ℝ)..t, F s x ω) =ᵐ[volume]
        fun x => ∫ s in (0 : ℝ)..t, G s x ω :=
  (ae_slab_and_time_sections_eq hF hG hEq).mono fun _ h _ ht =>
    timePrimitive_congr_ae_sections h.2 ht

/-- The negative temporal norm of a jointly measurable field is independent of its
pointwise almost-sure representative on the positive time slab. -/
theorem ae_timeRegLrENorm_congr_of_neg
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [SFinite P] {T a : ℝ} (ha : a < 0) (r : ℝ≥0∞)
    {F G : ℝ → Torus2 → Ω → E}
    (hF : Measurable (fun z : (ℝ × Torus2) × Ω => F z.1.1 z.1.2 z.2))
    (hG : Measurable (fun z : (ℝ × Torus2) × Ω => G z.1.1 z.1.2 z.2))
    (hEq : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, (fun ω => F t x ω) =ᵐ[P] fun ω => G t x ω) :
    (fun ω => timeRegLrENorm T a r (fun t x => F t x ω)) =ᵐ[P]
      fun ω => timeRegLrENorm T a r (fun t x => G t x ω) := by
  filter_upwards [ae_slab_and_time_sections_eq hF hG hEq] with ω hω
  let μ := (volume.restrict (Ioc (0 : ℝ) T)).prod (volume : Measure Torus2)
  let f (t : ℝ) (x : Torus2) := F t x ω
  let g (t : ℝ) (x : Torus2) := G t x ω
  have hFG : Function.uncurry f =ᵐ[μ] Function.uncurry g := hω.1
  have hMeas : AEStronglyMeasurable (Function.uncurry f) μ ↔
      AEStronglyMeasurable (Function.uncurry g) μ :=
    ⟨fun hf => hf.congr hFG, fun hg => hg.congr hFG.symm⟩
  have hInt : (∀ᵐ x ∂(volume : Measure Torus2), IntegrableOn (fun s => f s x) (Ioc 0 T)) ↔
      (∀ᵐ x ∂(volume : Measure Torus2), IntegrableOn (fun s => g s x) (Ioc 0 T)) := by
    exact ⟨fun hf => (hf.and hω.2).mono fun _ h => h.1.congr h.2,
      fun hg => (hg.and hω.2).mono fun _ h => h.1.congr h.2.symm⟩
  have hPrimitive (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :=
    timePrimitive_congr_ae_sections hω.2 ht
  change timeRegLrENorm T a r f = timeRegLrENorm T a r g
  rw [timeRegLrENorm, timeRegLrENorm, ite_eq_left ha, ite_eq_left ha]
  by_cases hf : AEStronglyMeasurable (Function.uncurry f) μ ∧
      ∀ᵐ x ∂(volume : Measure Torus2), IntegrableOn (fun s => f s x) (Ioc 0 T)
  · rw [ite_eq_left hf, ite_eq_left ((and_congr hMeas hInt).mp hf)]
    unfold timeHolderLrENorm
    congr 1
    · exact iSup_congr fun t => iSup_congr fun ht => eLpNorm_congr_ae (hPrimitive t ht)
    · refine iSup_congr fun s => iSup_congr fun hs => iSup_congr fun t => iSup_congr fun ht => ?_
      rw [eLpNorm_congr_ae ((hPrimitive t ⟨hs.1.trans ht.1.le, ht.2⟩).sub (hPrimitive s hs))]
  · rw [ite_eq_right hf, ite_eq_right (mt (and_congr hMeas hInt).mpr hf)]

/-- The zero range and plateau reduce the cutoff supremum to five adjacent cutoffs. -/
theorem eLpNorm_iSup_le_of_dyadic_cutoff_plateau
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p B : ℝ≥0∞} (hp : 1 ≤ p)
    (m : ℕ) (U : ℕ → Ω → ℝ≥0∞)
    (hMeas : ∀ k, AEMeasurable (U k) P)
    (hZero : ∀ k, k + 2 ≤ m → U k =ᵐ[P] 0)
    (hPlateau : ∀ k, m + 3 ≤ k → U k =ᵐ[P] U (m + 3))
    (hBound : ∀ k, eLpNorm (U k) p P ≤ B) :
    AEMeasurable (fun ω => ⨆ k, U k ω) P ∧
      eLpNorm (fun ω => ⨆ k, U k ω) p P ≤ 5 * B := by
  let V (i : ℕ) := U (m - 1 + i)
  let E : Ω → ℝ≥0∞ := ∑ i ∈ Finset.range 5, V i
  have hZ : ∀ᵐ ω ∂P, ∀ k, k + 2 ≤ m → U k ω = 0 := by
    refine ae_all_iff.2 fun k => ?_
    by_cases hk : k + 2 ≤ m
    · exact (hZero k hk).mono fun _ h _ => h
    · exact ae_of_all _ fun _ h => (hk h).elim
  have hP : ∀ᵐ ω ∂P, ∀ k, m + 3 ≤ k → U k ω = U (m + 3) ω := by
    refine ae_all_iff.2 fun k => ?_
    by_cases hk : m + 3 ≤ k
    · exact (hPlateau k hk).mono fun _ h _ => h
    · exact ae_of_all _ fun _ h => (hk h).elim
  have hDom : ∀ᵐ ω ∂P, (⨆ k, U k ω) ≤ E ω := by
    filter_upwards [hZ, hP] with ω hz hplateau
    refine iSup_le fun k => ?_
    by_cases hk : k + 2 ≤ m
    · exact (hz k hk).le.trans zero_le
    let k' := min k (m + 3)
    have hlow : m - 1 ≤ k' := le_min (by omega) (by omega)
    have hhigh : k' ≤ m + 3 := min_le_right _ _
    have he : U k ω = U k' ω := by
      by_cases h : k ≤ m + 3
      · simp only [k', min_eq_left h]
      · simpa only [k', min_eq_right (le_of_not_ge h)] using hplateau k (le_of_not_ge h)
    let j := k' - (m - 1)
    have hj : j ∈ Finset.range 5 := Finset.mem_range.2 (by dsimp only [j]; omega)
    have hj' : m - 1 + j = k' := by dsimp only [j]; omega
    rw [he, ← hj']
    simp only [E, Finset.sum_apply, V]
    exact Finset.single_le_sum (f := fun i => U (m - 1 + i) ω) (fun _ _ => zero_le) hj
  have hU := AEMeasurable.iSup hMeas
  refine ⟨hU, ?_⟩
  calc
    _ ≤ eLpNorm E p P := eLpNorm_mono_enorm_ae hU.aestronglyMeasurable
      (hDom.mono fun _ h => by simpa only [enorm_eq_self] using h)
    _ ≤ ∑ i ∈ Finset.range 5, eLpNorm (V i) p P := eLpNorm_sum_le hp
    _ ≤ ∑ _i ∈ Finset.range 5, B := Finset.sum_le_sum fun i _ => hBound (m - 1 + i)
    _ = 5 * B := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]

/-- The decay at the maximum of two dyadic indices is summable over every pair. -/
theorem tsum_pow_sq_max_le {q : ℝ≥0∞} (hq : q < 1) :
    (∑' ij : ℕ × ℕ, (q ^ 2) ^ max ij.1 ij.2) ≤ ((1 - q)⁻¹) ^ 2 ∧
      ((1 - q)⁻¹) ^ 2 ≠ ∞ := by
  have hg : (∑' j : ℕ, q ^ j) = (1 - q)⁻¹ := ENNReal.tsum_geometric _
  refine ⟨?_, ?_⟩
  · calc
      _ ≤ ∑' ij : ℕ × ℕ, q ^ ij.1 * q ^ ij.2 := tsum_le_tsum fun ij => by
        rw [← pow_mul, ← pow_add]
        exact pow_le_pow_of_le_one zero_le hq.le (by omega)
      _ = ∑' i : ℕ, q ^ i * (1 - q)⁻¹ := by
        rw [tsum_prod' (f := fun ij : ℕ × ℕ => q ^ ij.1 * q ^ ij.2)]
        simp_rw [ENNReal.tsum_mul_left, hg]
      _ = _ := by rw [ENNReal.tsum_mul_right, hg, pow_two]
  · exact ENNReal.pow_ne_top (hg ▸ (tsum_geometric_lt_top.mpr hq).ne)

/-- A geometric bound at the larger dyadic index gives an almost surely finite
sum over all ordered pairs, with the same (L^p) moment estimate. -/
theorem eLpNorm_tsum_dyadic_pair_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℝ} (hp : 1 ≤ p) {B q : ℝ≥0∞} (hB : B ≠ ∞) (hq : q < 1)
    (U : (ℕ × ℕ) → Ω → ℝ≥0∞) (hM : ∀ ij, AEMeasurable (U ij) P)
    (hU : ∀ ij, eLpNorm (U ij) (ENNReal.ofReal p) P ≤ B * (q ^ 2) ^ max ij.1 ij.2) :
    let S (ω : Ω) := ∑' ij, U ij ω
    AEMeasurable S P ∧ eLpNorm S (ENNReal.ofReal p) P ≤ B * ((1 - q)⁻¹) ^ 2 ∧
      ∀ᵐ ω ∂P, S ω < ∞ := by
  intro S
  let e := Nat.pairEquiv.symm
  let V (n : ℕ) := (hM (e n)).mk (U (e n))
  let b (n : ℕ) := B * (q ^ 2) ^ max (e n).1 (e n).2
  have hV (n : ℕ) : U (e n) =ᵐ[P] V n := (hM (e n)).ae_eq_mk
  have hVS : S =ᵐ[P] fun ω => ∑' n, V n ω := by
    filter_upwards [ae_all_iff.2 hV] with ω hω
    change (∑' ij, U ij ω) = _
    rw [← e.tsum_eq (fun ij => U ij ω)]
    exact tsum_congr hω
  have hVBound (n : ℕ) : eLpNorm (V n) (ENNReal.ofReal p) P ≤ b n :=
    (eLpNorm_congr_ae (hV n).symm).le.trans (hU (e n))
  have hSum : eLpNorm (fun ω => ∑' n, V n ω) (ENNReal.ofReal p) P ≤ ∑' n, b n := by
    have h := eLpNorm_tsum_weighted_iSup_ennreal_le (ι := fun _ => Unit)
      (D := fun n _ => V n) (fun n _ => (hM (e n)).measurable_mk) hp (fun _ => 1) b
      (fun _ => ENNReal.one_ne_top) (fun n _ => hVBound n)
    simpa only [iSup_unique, one_mul, Fintype.card_unit, Nat.cast_one, ENNReal.one_rpow] using h
  have hBound : eLpNorm S (ENNReal.ofReal p) P ≤ B * ((1 - q)⁻¹) ^ 2 := by
    rw [eLpNorm_congr_ae hVS]
    refine hSum.trans ?_
    change (∑' n, B * (q ^ 2) ^ max (e n).1 (e n).2) ≤ _
    rw [e.tsum_eq (fun ij => B * (q ^ 2) ^ max ij.1 ij.2), ENNReal.tsum_mul_left]
    exact mul_le_mul_right (tsum_pow_sq_max_le hq).1 _
  have hMeas : AEMeasurable S P := AEMeasurable.tsum hM
  refine ⟨hMeas, hBound, ae_lt_top' hMeas ?_⟩
  have hOne : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hL1 : (∫⁻ ω, S ω ∂P) ≤ eLpNorm S (ENNReal.ofReal p) P := by
    simpa only [eLpNorm_one_eq_lintegral_enorm hMeas.aestronglyMeasurable, enorm_eq_self] using
      (eLpNorm_le_eLpNorm_of_exponent_le (μ := P) (f := S) hOne)
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hB (tsum_pow_sq_max_le hq).2) (hL1.trans hBound)

section CurvatureBand

variable {n : ℕ} {𝔤 E Ω : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]

/-- The negative time-norm moment bound for a curvature Wick band pair is uniform
over the dyadic cutoffs (L11482–11485). Above the cutoff one of the factors
vanishes, and below the plateau both factors agree with the unregulated bands.
Together these facts leave at most five cutoffs in the bound for each pair. -/
theorem IsInitialClassFlow.exists_dyadic_curvature_tensorBand_iSup_timeRegLrENorm_le
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
    [MeasurableSpace (OneFormVal 𝔤 ⊗[ℝ] OneFormVal 𝔤)]
    [BorelSpace (OneFormVal 𝔤 ⊗[ℝ] OneFormVal 𝔤)]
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
      ∀ j : Fin 2 → ℕ,
      let m := max (j 0) (j 1)
      let R := 16 * min ((((2 : ℝ) ^ j 0) ^ 2)⁻¹) ((((2 : ℝ) ^ j 1) ^ 2)⁻¹)
      let M := 2 * (C * G ^ 2) * (C * G ^ 2)
      ∃ (X : ℕ → Fin 2 → (Icc (0 : ℝ) T × Torus2) × Ω → OneFormVal 𝔤)
        (Q : ℕ → (Icc (0 : ℝ) T × Torus2) × Ω → OneFormVal 𝔤 ⊗[ℝ] OneFormVal 𝔤),
        (∀ k i, Measurable (X k i)) ∧ (∀ k, Measurable (Q k)) ∧
        (∀ k a, Integrable (fun ω => X k 0 (a, ω) ⊗ₜ[ℝ] X k 1 (a, ω)) P) ∧
        (∀ k a ω, Q k (a, ω) = X k 0 (a, ω) ⊗ₜ[ℝ] X k 1 (a, ω) -
          ∫ ξ, X k 0 (a, ξ) ⊗ₜ[ℝ] X k 1 (a, ξ) ∂P) ∧
        (∀ k i (a : Icc (0 : ℝ) T × Torus2), 0 < (a.1 : ℝ) → ∀ᵐ ω ∂P,
          Tendsto (fun r => noisePathIntegral (w ω)
            (lagLocalizedCovariantHeatKernel q ρ χ ((1 / 2 : ℝ) ^ k) ((2 : ℝ) ^ j i) a.1 a.2)
            r a.1) (𝓝[>] (0 : ℝ)) (𝓝 (X k i (a, ω)))) ∧
        (∀ k, k + 2 ≤ m → ∀ a, (fun ω => Q k (a, ω)) =ᵐ[P] 0) ∧
        (∀ k, m + 3 ≤ k → ∀ a, (fun ω => Q k (a, ω)) =ᵐ[P] fun ω => Q (m + 3) (a, ω)) ∧
        ∀ (γ β p : ℝ) (r : ℝ≥0∞), 0 < γ → γ < 1 → p⁻¹ < β - γ → 1 / 2 ≤ β → β ≤ 1 →
          1 ≤ p → 1 ≤ r → r ≤ ENNReal.ofReal p →
          let U (k : ℕ) (ω : Ω) := timeRegLrENorm T (γ - 1) r
            (fun t x => Q k ((projIcc (0 : ℝ) T hI.1.1.le t, x), ω))
          (∀ k, AEStronglyMeasurable (U k) P) ∧
          (∀ᵐ ω ∂P, (∀ k, k + 2 ≤ m → U k ω = 0) ∧
            ∀ k, m + 3 ≤ k → U k ω = U (m + 3) ω) ∧
          AEMeasurable (fun ω => ⨆ k, U k ω) P ∧
          eLpNorm (fun ω => ⨆ k, U k ω) (ENNReal.ofReal p) P ≤
            5 * (12 * ((Module.finrank ℝ (OneFormVal 𝔤) ^ 2 : ℕ) *
                ENNReal.ofReal (24 * p * Real.sqrt M * (2 * R) ^ (1 - β)) *
                (volume (univ : Set Torus2)) ^ (1 / r.toReal)) *
              (1 - ((2 : ℝ≥0∞)⁻¹) ^ (β - γ - p⁻¹))⁻¹) := by
  intro G
  obtain ⟨C, hC, hBand⟩ :=
    hI.exists_measurable_lagLocalizedCurvature_tensorBand_timeRegLrENorm_le hW hκ hT hq
  refine ⟨C, hC, ?_⟩
  intro ρ χ hρ hχsmooth hχ hSupp j m R M
  let N (i : Fin 2) := (2 : ℝ) ^ j i
  let K (k : ℕ) (i : Fin 2) (a : Icc (0 : ℝ) T × Torus2) :=
    lagLocalizedCovariantHeatKernel q ρ χ ((1 / 2 : ℝ) ^ k) (N i) a.1 a.2
  choose F X Q _hF hRows hX hQ hXAe hInt hCenter _hCoords hLink hMoment using
    fun k : ℕ => hBand hρ hχsmooth hχ hSupp ((1 / 2 : ℝ) ^ k) N (fun i => by
      dsimp only [N]
      positivity)
  have hRowEq (k l : ℕ) (i : Fin 2) (a : Icc (0 : ℝ) T × Torus2)
      (hK : K k i a = K l i a) : F k i a = F l i a := by
    funext e
    have h := hRows k i a e
    change (F k i a e : Lp _ 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (K k i a) e 0 a.1 at h
    rw [hK] at h
    exact Subtype.ext (Lp.ext (h.trans (hRows l i a e).symm))
  have hZero (k : ℕ) (hk : k + 2 ≤ m) (a : Icc (0 : ℝ) T × Torus2) :
      (fun ω => Q k (a, ω)) =ᵐ[P] 0 := by
    obtain ⟨i, hi⟩ : ∃ i, m = j i := by
      rcases le_total (j 0) (j 1) with h | h
      · exact ⟨1, max_eq_right h⟩
      · exact ⟨0, max_eq_left h⟩
    have hK : K k i a = 0 :=
      lagLocalizedCovariantHeatKernel_dyadic_eq_zero q hρ hSupp (hi ▸ hk) a.1 a.2
    have hF₀ : F k i a = 0 := by
      funext e
      have h := hRows k i a e
      change (F k i a e : Lp _ 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (K k i a) e 0 a.1 at h
      rw [hK] at h
      have hRow₀ : cylindricalKernelRowOn
          (0 : ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) e 0 a.1 = 0 := by
        funext z
        by_cases hz : z.1 ∈ Ioc (0 : ℝ) (a.1 : ℝ)
        · simp [cylindricalKernelRowOn, hz, cylindricalKernelRow_eq_adjoint]
        · simp [cylindricalKernelRowOn, hz]
      rw [hRow₀] at h
      exact Subtype.ext (Lp.ext (h.trans
        (Lp.coeFn_zero (E := OneFormVal 𝔤) (p := 2)
          (μ := (volume : Measure (ℝ × Torus2)))).symm))
    have hX₀ : (fun ω => X k i (a, ω)) =ᵐ[P] 0 := by
      refine (hXAe k i a).trans ?_
      rw [hF₀]
      filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P)] with ω hω
      simp only [IsCylindricalWiener.cylindricalVectorIntegral, Pi.zero_apply, map_zero,
        hω, zero_smul, Finset.sum_const_zero]
    have hProduct : (fun ω => X k 0 (a, ω) ⊗ₜ[ℝ] X k 1 (a, ω)) =ᵐ[P] 0 := by
      filter_upwards [hX₀] with ω hω
      change X k 0 (a, ω) ⊗ₜ[ℝ] X k 1 (a, ω) = 0
      fin_cases i
      · change X k 0 (a, ω) = 0 at hω
        rw [hω, TensorProduct.zero_tmul]
      · change X k 1 (a, ω) = 0 at hω
        rw [hω, TensorProduct.tmul_zero]
    have hMean : (∫ ξ, X k 0 (a, ξ) ⊗ₜ[ℝ] X k 1 (a, ξ) ∂P) = 0 :=
      (integral_congr_ae hProduct).trans (integral_zero Ω _)
    filter_upwards [hProduct] with ω hω
    change Q k (a, ω) = 0
    rw [hCenter, hMean, sub_zero]
    exact hω
  have hPlateau (k : ℕ) (hk : m + 3 ≤ k) (a : Icc (0 : ℝ) T × Torus2) :
      (fun ω => Q k (a, ω)) =ᵐ[P] fun ω => Q (m + 3) (a, ω) := by
    have hEqual (i : Fin 2) :
        (fun ω => X k i (a, ω)) =ᵐ[P] fun ω => X (m + 3) i (a, ω) := by
      have hi : j i ≤ m := by
        fin_cases i
        · exact le_max_left _ _
        · exact le_max_right _ _
      have hK : K k i a = K (m + 3) i a :=
        (lagLocalizedCovariantHeatKernel_dyadic_eq_unregulated q hρ hSupp
          (by omega : j i + 3 ≤ k) a.1 a.2).trans
          (lagLocalizedCovariantHeatKernel_dyadic_eq_unregulated q hρ hSupp
            (by omega : j i + 3 ≤ m + 3) a.1 a.2).symm
      have h := hXAe k i a
      rw [hRowEq k (m + 3) i a hK] at h
      exact h.trans (hXAe (m + 3) i a).symm
    have hProduct : (fun ω => X k 0 (a, ω) ⊗ₜ[ℝ] X k 1 (a, ω)) =ᵐ[P]
        fun ω => X (m + 3) 0 (a, ω) ⊗ₜ[ℝ] X (m + 3) 1 (a, ω) := by
      filter_upwards [hEqual 0, hEqual 1] with ω h₀ h₁
      exact congrArg₂ (fun u v => u ⊗ₜ[ℝ] v) h₀ h₁
    filter_upwards [hProduct] with ω hω
    simp only [hCenter, integral_congr_ae hProduct, hω]
  refine ⟨X, Q, hX, hQ, hInt, hCenter, hLink, hZero, hPlateau, ?_⟩
  intro γ β p r hγ₀ hγ₁ hgap hβ₀ hβ₁ hp hr hrp U
  let Q' (k : ℕ) (t : ℝ) (x : Torus2) (ω : Ω) := Q k ((projIcc 0 T hI.1.1.le t, x), ω)
  have hQ' (k : ℕ) : Measurable (fun z : (ℝ × Torus2) × Ω => Q' k z.1.1 z.1.2 z.2) :=
    (hQ k).comp (((continuous_projIcc.measurable.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hZeroNorm (k : ℕ) (hk : k + 2 ≤ m) : U k =ᵐ[P] 0 := by
    have h := ae_timeRegLrENorm_congr_of_neg (T := T) (G := fun _ _ _ => 0)
      (sub_neg.mpr hγ₁) r (hQ' k)
      (measurable_const (a := (0 : OneFormVal 𝔤 ⊗[ℝ] OneFormVal 𝔤)))
      (fun t _ x => hZero k hk (projIcc 0 T hI.1.1.le t, x))
    have hMeas : AEStronglyMeasurable (Function.uncurry fun (_ : ℝ) (_ : Torus2) =>
          (0 : OneFormVal 𝔤 ⊗[ℝ] OneFormVal 𝔤))
        ((volume.restrict (Ioc 0 T)).prod volume) := aestronglyMeasurable_const
    exact h.trans (ae_of_all _ fun _ => by
      simp [timeRegLrENorm, timeHolderLrENorm, sub_neg.mpr hγ₁, hMeas])
  have hPlateauNorm (k : ℕ) (hk : m + 3 ≤ k) : U k =ᵐ[P] U (m + 3) :=
    ae_timeRegLrENorm_congr_of_neg (T := T) (sub_neg.mpr hγ₁) r (hQ' k) (hQ' (m + 3))
      (fun t _ x => hPlateau k hk (projIcc 0 T hI.1.1.le t, x))
  have hM (k : ℕ) := hMoment k γ β p r hγ₀ hγ₁ hgap hβ₀ hβ₁ hp hr hrp
  refine ⟨fun k => (hM k).1, ?_,
    eLpNorm_iSup_le_of_dyadic_cutoff_plateau
      (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp) m U
      (fun k => (hM k).1.aemeasurable) hZeroNorm hPlateauNorm (fun k => (hM k).2)⟩
  refine Eventually.and (ae_all_iff.2 fun k => ?_) (ae_all_iff.2 fun k => ?_)
  · by_cases hk : k + 2 ≤ m
    · exact (hZeroNorm k hk).mono fun _ h _ => h
    · exact ae_of_all _ fun _ h => (hk h).elim
  · by_cases hk : m + 3 ≤ k
    · exact (hPlateauNorm k hk).mono fun _ h _ => h
    · exact ae_of_all _ fun _ h => (hk h).elim

/-- Summing the cutoff suprema of the negative time norms over all curvature
Wick band pairs gives an almost surely finite series (L11484–11487). The
representatives retain their relation to the same Wiener path. -/
theorem IsInitialClassFlow.exists_dyadic_curvature_tensorBand_summable_timeRegLrENorm
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
    [MeasurableSpace (OneFormVal 𝔤 ⊗[ℝ] OneFormVal 𝔤)]
    [BorelSpace (OneFormVal 𝔤 ⊗[ℝ] OneFormVal 𝔤)]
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
      let M := 2 * (C * G ^ 2) * (C * G ^ 2)
      let j (ij : ℕ × ℕ) (i : Fin 2) := (![ij.1, ij.2] : Fin 2 → ℕ) i
      ∃ (X : (ℕ × ℕ) → ℕ → Fin 2 → (Icc (0 : ℝ) T × Torus2) × Ω → OneFormVal 𝔤)
        (Q : (ℕ × ℕ) → ℕ → (Icc (0 : ℝ) T × Torus2) × Ω →
          OneFormVal 𝔤 ⊗[ℝ] OneFormVal 𝔤),
        (∀ ij k i, Measurable (X ij k i)) ∧ (∀ ij k, Measurable (Q ij k)) ∧
        (∀ ij k a, Integrable (fun ω => X ij k 0 (a, ω) ⊗ₜ[ℝ] X ij k 1 (a, ω)) P) ∧
        (∀ ij k a ω, Q ij k (a, ω) = X ij k 0 (a, ω) ⊗ₜ[ℝ] X ij k 1 (a, ω) -
          ∫ ξ, X ij k 0 (a, ξ) ⊗ₜ[ℝ] X ij k 1 (a, ξ) ∂P) ∧
        (∀ ij k i (a : Icc (0 : ℝ) T × Torus2), 0 < (a.1 : ℝ) → ∀ᵐ ω ∂P,
          Tendsto (fun r => noisePathIntegral (w ω)
            (lagLocalizedCovariantHeatKernel q ρ χ ((1 / 2 : ℝ) ^ k)
              ((2 : ℝ) ^ j ij i) a.1 a.2) r a.1) (𝓝[>] (0 : ℝ)) (𝓝 (X ij k i (a, ω)))) ∧
        (∀ ij k, k + 2 ≤ max ij.1 ij.2 → ∀ a, (fun ω => Q ij k (a, ω)) =ᵐ[P] 0) ∧
        (∀ ij k, max ij.1 ij.2 + 3 ≤ k → ∀ a, (fun ω => Q ij k (a, ω)) =ᵐ[P]
          fun ω => Q ij (max ij.1 ij.2 + 3) (a, ω)) ∧
        ∀ (γ β p : ℝ) (r : ℝ≥0∞), 0 < γ → γ < 1 → p⁻¹ < β - γ → 1 / 2 ≤ β → β < 1 →
          1 ≤ p → 1 ≤ r → r ≤ ENNReal.ofReal p →
          let U (ij : ℕ × ℕ) (k : ℕ) (ω : Ω) := timeRegLrENorm T (γ - 1) r
            (fun t x => Q ij k ((projIcc (0 : ℝ) T hI.1.1.le t, x), ω))
          let W (ω : Ω) := ∑' ij, ⨆ k, U ij k ω
          let a := ((2 : ℝ≥0∞)⁻¹) ^ (1 - β)
          let D := 5 * (12 * ((Module.finrank ℝ (OneFormVal 𝔤) ^ 2 : ℕ) *
              ENNReal.ofReal (24 * p * Real.sqrt M * (32 : ℝ) ^ (1 - β)) *
              (volume (univ : Set Torus2)) ^ (1 / r.toReal)) *
            (1 - ((2 : ℝ≥0∞)⁻¹) ^ (β - γ - p⁻¹))⁻¹)
          AEMeasurable W P ∧ eLpNorm W (ENNReal.ofReal p) P ≤ D * ((1 - a)⁻¹) ^ 2 ∧
            ∀ᵐ ω ∂P, W ω < ∞ := by
  intro G
  obtain ⟨C, hC, hBand⟩ :=
    hI.exists_dyadic_curvature_tensorBand_iSup_timeRegLrENorm_le hW hκ hT hq
  refine ⟨C, hC, ?_⟩
  intro ρ χ hρ hχsmooth hχ hSupp M j
  choose X Q hX hQ hInt hCenter hLink hZero hPlateau hMoment using
    fun ij : ℕ × ℕ => hBand hρ hχsmooth hχ hSupp (j ij)
  refine ⟨X, Q, hX, hQ, hInt, hCenter, hLink, hZero, hPlateau, ?_⟩
  intro γ β p r hγ₀ hγ₁ hgap hβ₀ hβ₁ hp hr hrp U W a D
  have ha : a < 1 :=
    ENNReal.rpow_lt_one (ENNReal.inv_lt_one.2 (by norm_num)) (sub_pos.mpr hβ₁)
  have hLoss : (1 - ((2 : ℝ≥0∞)⁻¹) ^ (β - γ - p⁻¹))⁻¹ ≠ ∞ := by
    apply ENNReal.inv_ne_top.2
    exact (tsub_pos_of_lt (ENNReal.rpow_lt_one (ENNReal.inv_lt_one.2 (by norm_num))
      (sub_pos.mpr hgap))).ne'
  have hD : D ≠ ∞ := by
    dsimp only [D]
    refine ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ?_) hLoss)
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _))
  have hInv (k : ℕ) : (((2 : ℝ) ^ k) ^ 2)⁻¹ = (2 : ℝ)⁻¹ ^ (2 * k) := by
    rw [pow_mul, ← inv_pow, ← inv_pow]
    simp only [pow_right_comm]
  have hRadius (ij : ℕ × ℕ) :
      2 * (16 * min ((((2 : ℝ) ^ j ij 0) ^ 2)⁻¹) ((((2 : ℝ) ^ j ij 1) ^ 2)⁻¹)) =
        32 * (2 : ℝ)⁻¹ ^ (2 * max ij.1 ij.2) := by
    change 2 * (16 * min ((((2 : ℝ) ^ ij.1) ^ 2)⁻¹) ((((2 : ℝ) ^ ij.2) ^ 2)⁻¹)) = _
    rw [hInv, hInv]
    have hPow {i k : ℕ} (h : i ≤ k) :
        (2 : ℝ)⁻¹ ^ (2 * k) ≤ (2 : ℝ)⁻¹ ^ (2 * i) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rcases le_total ij.1 ij.2 with h | h
    · rw [max_eq_right h, min_eq_right (hPow h)]
      ring
    · rw [max_eq_left h, min_eq_left (hPow h)]
      ring
  have hWeight (ij : ℕ × ℕ) : ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (2 * max ij.1 ij.2)) ^ (1 - β)) =
      (a ^ 2) ^ max ij.1 ij.2 := by
    rw [← ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
    change (((2 : ℝ≥0∞)⁻¹) ^ (2 * max ij.1 ij.2)) ^ (1 - β) =
      ((((2 : ℝ≥0∞)⁻¹) ^ (1 - β)) ^ (2 : ℕ)) ^ max ij.1 ij.2
    rw [← pow_mul, ← ENNReal.rpow_natCast_mul, ← ENNReal.rpow_mul_natCast]
    congr 1
    ring
  have hM (ij : ℕ × ℕ) := hMoment ij γ β p r hγ₀ hγ₁ hgap hβ₀ hβ₁.le hp hr hrp
  refine eLpNorm_tsum_dyadic_pair_le hp hD ha (fun ij ω => ⨆ k, U ij k ω)
    (fun ij => (hM ij).2.2.1) (fun ij => ?_)
  refine ((hM ij).2.2.2).trans_eq ?_
  rw [hRadius ij, Real.mul_rpow (by norm_num) (by positivity)]
  rw [← mul_assoc (24 * p * Real.sqrt M), ENNReal.ofReal_mul (by positivity), hWeight]
  dsimp only [D]
  ac_rfl

end CurvatureBand

end YangMillsGlobal

end
