/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CurvatureTensorWick
public import YangMillsGlobal.Stochastic.DerivativeDuhamelClosedRows
public import YangMillsGlobal.Stochastic.QuadraticHigherMoments
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import YangMillsGlobal.Deterministic.HiggsEvolution

/-! # Jointly measurable order-zero curvature tensor bands

The two order-zero curvature bands are realized as one jointly measurable
centered tensor product over time and position. Its tensor-basis coordinates
are the same-noise centered pairs, and the second-chaos moment estimates of the
scalar bands transfer coordinatewise. The fixed-interval bound then gives
an estimate of the spatial Lʳ norm of the primitive's increments.
-/

public section

open ENNReal Filter MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace TensorProduct Topology

namespace YangMillsGlobal

section SpatialMoment

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

private theorem eLpNorm_rpow_toReal_eq_lintegral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → E} (hf : Measurable f) {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ∞) :
    eLpNorm f p μ ^ p.toReal = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp hf.aestronglyMeasurable, ← ENNReal.rpow_mul,
    one_div, inv_mul_cancel₀ (ENNReal.toReal_pos hp₀ hp).ne', ENNReal.rpow_one]

private theorem eLpNorm_mixed_spatial_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Torus2 → Ω → E}
    (hF : Measurable (Function.uncurry F)) {p r C : ℝ≥0∞}
    (hr₀ : 0 < r) (hrp : r ≤ p) (hp : p ≠ ∞)
    (hC : ∀ x, eLpNorm (F x) p P ≤ C) :
    eLpNorm (fun ω => eLpNorm (fun x => F x ω) r volume) p P ≤
      C * (volume (univ : Set Torus2)) ^ (1 / r.toReal) := by
  have hp₀ : p ≠ 0 := (hr₀.trans_le hrp).ne'
  have hr : r ≠ ∞ := ne_top_of_le_ne_top hp hrp
  let q := p.toReal
  have hq : 0 < q := ENNReal.toReal_pos hp₀ hp
  let v := volume (univ : Set Torus2)
  have hv₀ : v ≠ 0 := by
    dsimp only [v]
    rw [torus_volume_univ, ENNReal.ofReal_ne_zero_iff]
    positivity
  have hv : v ≠ ∞ := measure_ne_top _ _
  let δ := 1 / r.toReal - 1 / q
  have hδ : 0 ≤ δ := sub_nonneg.mpr
    (one_div_le_one_div_of_le (ENNReal.toReal_pos hr₀.ne' hr) (ENNReal.toReal_mono hp hrp))
  let K := v ^ δ
  have hK : K ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hδ hv
  let G (ω : Ω) := eLpNorm (fun x => F x ω) r volume
  let H (ω : Ω) := eLpNorm (fun x => F x ω) p volume
  have hG : Measurable G := by
    have hInt : Measurable (fun ω => ∫⁻ x : Torus2, ‖F x ω‖ₑ ^ r.toReal) :=
      ((hF.comp measurable_swap).enorm.pow_const _).lintegral_prod_right'
    have hEq : G = fun ω => (∫⁻ x : Torus2, ‖F x ω‖ₑ ^ r.toReal) ^ (1 / r.toReal) := by
      funext ω
      exact eLpNorm_eq_lintegral_rpow_enorm_toReal hr₀.ne' hr
        hF.of_uncurry_right.aestronglyMeasurable
    rw [hEq]
    exact hInt.pow_const _
  have hX (ω : Ω) : G ω ≤ H ω * K :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ hrp hF.of_uncurry_right.aestronglyMeasurable
  have hH : ∫⁻ ω, H ω ^ q ∂P ≤ C ^ q * v := by
    calc
      ∫⁻ ω, H ω ^ q ∂P = ∫⁻ ω, ∫⁻ x : Torus2, ‖F x ω‖ₑ ^ q ∂volume ∂P :=
        lintegral_congr fun ω => eLpNorm_rpow_toReal_eq_lintegral (μ := volume)
          (f := fun x => F x ω) hF.of_uncurry_right hp₀ hp
      _ = ∫⁻ x : Torus2, ∫⁻ ω, ‖F x ω‖ₑ ^ q ∂P ∂volume :=
        lintegral_lintegral_swap ((hF.comp measurable_swap).enorm.pow_const q).aemeasurable
      _ ≤ ∫⁻ x : Torus2, C ^ q ∂volume := lintegral_mono fun x => by
        rw [← eLpNorm_rpow_toReal_eq_lintegral (μ := P) (f := F x) hF.of_uncurry_left hp₀ hp]
        exact ENNReal.rpow_le_rpow (hC x) hq.le
      _ = C ^ q * v := lintegral_const _
  have hL : ∫⁻ ω, G ω ^ q ∂P ≤ K ^ q * (C ^ q * v) := by
    calc
      _ ≤ ∫⁻ ω, K ^ q * H ω ^ q ∂P := lintegral_mono fun ω => by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hq.le, mul_comm K]
        exact ENNReal.rpow_le_rpow (hX ω) hq.le
      _ = K ^ q * ∫⁻ ω, H ω ^ q ∂P :=
        lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le hK)
      _ ≤ K ^ q * (C ^ q * v) := by gcongr
  have hCancel (k : ℝ≥0∞) : (k ^ q) ^ (1 / q) = k := by
    rw [← ENNReal.rpow_mul, one_div, mul_inv_cancel₀ hq.ne', ENNReal.rpow_one]
  change eLpNorm G p P ≤ _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp hG.aestronglyMeasurable]
  change (∫⁻ ω, G ω ^ q ∂P) ^ (1 / q) ≤ _
  calc
    _ ≤ (K ^ q * (C ^ q * v)) ^ (1 / q) :=
      ENNReal.rpow_le_rpow hL (by positivity)
    _ = K * (C * v ^ (1 / q)) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hCancel, hCancel]
    _ = C * v ^ (1 / r.toReal) := by
      rw [mul_left_comm, show K = v ^ δ from rfl, ← ENNReal.rpow_add _ _ hv₀ hv]
      rw [show δ + 1 / q = 1 / r.toReal from sub_add_cancel _ _]

end SpatialMoment

section CenteredCoordinates

variable {Y Ω ι : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι]

/-- A basis coordinate of a centered tensor product is the centered product of
the two tested factors, for any almost-everywhere versions of the factors. -/
private theorem ae_repr_centeredTensor_eq (e : OrthonormalBasis ι ℝ Y)
    {X Z X' Z' : Ω → Y} (hInt : Integrable (fun ω => X ω ⊗ₜ[ℝ] Z ω) P)
    (hX : X =ᵐ[P] X') (hZ : Z =ᵐ[P] Z') (ij : ι × ι) :
    (fun ω => (e.tensorProduct e).repr
        (X ω ⊗ₜ[ℝ] Z ω - ∫ ξ, X ξ ⊗ₜ[ℝ] Z ξ ∂P) ij) =ᵐ[P]
      fun ω => inner ℝ (e ij.1) (X' ω) * inner ℝ (e ij.2) (Z' ω) -
        ∫ ξ, inner ℝ (e ij.1) (X' ξ) * inner ℝ (e ij.2) (Z' ξ) ∂P := by
  have hMean : inner ℝ ((e.tensorProduct e) ij) (∫ ξ, X ξ ⊗ₜ[ℝ] Z ξ ∂P) =
      ∫ ξ, inner ℝ (e ij.1) (X' ξ) * inner ℝ (e ij.2) (Z' ξ) ∂P := by
    change (innerSL ℝ ((e.tensorProduct e) ij)) (∫ ξ, X ξ ⊗ₜ[ℝ] Z ξ ∂P) = _
    rw [← ContinuousLinearMap.integral_comp_comm _ hInt]
    refine integral_congr_ae ?_
    filter_upwards [hX, hZ] with ξ hx hz
    change inner ℝ ((e.tensorProduct e) ij) (X ξ ⊗ₜ[ℝ] Z ξ) = _
    rw [OrthonormalBasis.tensorProduct_apply', TensorProduct.inner_tmul, hx, hz]
  filter_upwards [hX, hZ] with ω hx hz
  rw [OrthonormalBasis.repr_apply_apply, inner_sub_right, hMean,
    OrthonormalBasis.tensorProduct_apply', TensorProduct.inner_tmul, hx, hz]

end CenteredCoordinates

section CurvatureBand

variable {n : ℕ} {𝔤 E Ω : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]

/-- The two order-zero curvature bands form one jointly measurable centered
tensor product over the time-position space. Each tensor-basis coordinate is
the same-noise centered pair of the canonical rows, and the coordinatewise
second-chaos bounds give the tensor bounds at each positive time and on each
fixed time interval at one position. The mixed moment bound controls the
Lʳ norm in space of the time integral. -/
theorem IsInitialClassFlow.exists_measurable_lagLocalizedCurvature_tensorBand_eLpNorm_le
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
      ∀ (ε : ℝ) (N : Fin 2 → ℝ), (∀ i, 0 < N i) →
      let ι := Fin (Module.finrank ℝ (OneFormVal 𝔤))
      let e := stdOrthonormalBasis ℝ (OneFormVal 𝔤)
      let R := 16 * min ((N 0 ^ 2)⁻¹) ((N 1 ^ 2)⁻¹)
      let M := 2 * (C * G ^ 2) * (C * G ^ 2)
      ∃ (F : Fin 2 → Icc (0 : ℝ) T × Torus2 → ι → cylindricalIntervalClosure (OneFormVal 𝔤))
        (X : Fin 2 → (Icc (0 : ℝ) T × Torus2) × Ω → OneFormVal 𝔤)
        (Q : (Icc (0 : ℝ) T × Torus2) × Ω → OneFormVal 𝔤 ⊗[ℝ] OneFormVal 𝔤),
        (∀ i j, Continuous (fun a => F i a j)) ∧
        (∀ i a j, (F i a j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn (lagLocalizedCovariantHeatKernel q ρ χ ε (N i) a.1 a.2)
            j 0 a.1) ∧
        (∀ i, Measurable (X i)) ∧ Measurable Q ∧
        (∀ i a, (fun ω => X i (a, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (F i a)) ∧
        (∀ a, Integrable (fun ω => X 0 (a, ω) ⊗ₜ[ℝ] X 1 (a, ω)) P) ∧
        (∀ a ω, Q (a, ω) = X 0 (a, ω) ⊗ₜ[ℝ] X 1 (a, ω) -
          ∫ ξ, X 0 (a, ξ) ⊗ₜ[ℝ] X 1 (a, ξ) ∂P) ∧
        (∀ a ij, (fun ω => (e.tensorProduct e).repr (Q (a, ω)) ij) =ᵐ[P]
          hW.centeredPairLp (F 0 a ij.1) (F 1 a ij.2)) ∧
        (∀ i (a : Icc (0 : ℝ) T × Torus2), 0 < (a.1 : ℝ) → ∀ᵐ ω ∂P,
          Tendsto (fun r => noisePathIntegral (w ω)
            (lagLocalizedCovariantHeatKernel q ρ χ ε (N i) a.1 a.2) r a.1)
            (𝓝[>] (0 : ℝ)) (𝓝 (X i (a, ω)))) ∧
        (∀ a : Icc (0 : ℝ) T × Torus2, 0 < (a.1 : ℝ) → ∀ p : ℝ, 1 ≤ p →
          MemLp (fun ω => Q (a, ω)) (ENNReal.ofReal p) P ∧
          eLpNorm (fun ω => Q (a, ω)) (ENNReal.ofReal p) P ≤
            (Module.finrank ℝ (OneFormVal 𝔤) ^ 2 : ℕ) *
              ENNReal.ofReal (24 * p * Real.sqrt M)) ∧
        (∀ (x : Torus2) {l r : ℝ}, 0 ≤ l → l ≤ r → r ≤ T →
          let f (t : ℝ) (ω : Ω) := Q ((projIcc (0 : ℝ) T hI.1.1.le t, x), ω)
          (∀ᵐ ω ∂P, IntervalIntegrable (fun t => f t ω) volume l r) ∧
          ∀ p : ℝ, 1 ≤ p →
            MemLp (fun ω => ∫ t in l..r, f t ω) (ENNReal.ofReal p) P ∧
            eLpNorm (fun ω => ∫ t in l..r, f t ω) (ENNReal.ofReal p) P ≤
              (Module.finrank ℝ (OneFormVal 𝔤) ^ 2 : ℕ) *
                ENNReal.ofReal (24 * p * Real.sqrt ((r - l) * min (r - l) (2 * R) * M))) ∧
        ∀ {l r : ℝ}, 0 ≤ l → l ≤ r → r ≤ T →
          ∀ (rSpace : ℝ≥0∞) (p : ℝ), 0 < rSpace → 1 ≤ p → rSpace ≤ ENNReal.ofReal p →
            eLpNorm (fun ω => eLpNorm (fun x : Torus2 =>
              ∫ t in l..r, Q ((projIcc (0 : ℝ) T hI.1.1.le t, x), ω))
              rSpace volume) (ENNReal.ofReal p) P ≤
              ((Module.finrank ℝ (OneFormVal 𝔤) ^ 2 : ℕ) *
                ENNReal.ofReal (24 * p * Real.sqrt ((r - l) * min (r - l) (2 * R) * M))) *
              (volume (univ : Set Torus2)) ^ (1 / rSpace.toReal) := by
  intro G
  obtain ⟨C, hC, hScalar⟩ :=
    hI.exists_measurable_lagLocalizedCurvature_quadraticBand_eLpNorm_le hW hκ hT hq
  obtain ⟨_, _, hLimit⟩ := hI.exists_eLpNorm_lagLocalizedCurvature_le hW hκ hT hq
  refine ⟨C, hC, ?_⟩
  intro ρ χ hρ hχsmooth hχ hSupp ε N hN ι e R M
  let : CompactSpace (Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  choose F hF hRows using fun i : Fin 2 =>
    hI.exists_continuous_lagLocalizedCurvature_timeSpace_inputs hκ hT hq hρ hχsmooth hχ hSupp
      ε (hN i)
  obtain ⟨X₀, X₁, Q, hX₀, hX₁, hQ, hX₀Ae, hX₁Ae, hInt, hCenter, hCoords⟩ :=
    hW.exists_measurable_tensorWick_family_of_continuous (A := Icc (0 : ℝ) T × Torus2)
      (F 0) (F 1) (hF 0) (hF 1)
  have hXAe : ∀ (i : Fin 2) (a : Icc (0 : ℝ) T × Torus2),
      (fun ω => (![X₀, X₁] : Fin 2 → _ → OneFormVal 𝔤) i (a, ω)) =ᵐ[P]
        hW.cylindricalVectorIntegral (F i a) :=
    Fin.forall_fin_two.2 ⟨hX₀Ae, hX₁Ae⟩
  -- The tensor factors are the initial-face limits of the localized noise.
  have hLink (i : Fin 2) (a : Icc (0 : ℝ) T × Torus2) (ha : 0 < (a.1 : ℝ)) :
      ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (w ω)
        (lagLocalizedCovariantHeatKernel q ρ χ ε (N i) a.1 a.2) r a.1)
        (𝓝[>] (0 : ℝ)) (𝓝 ((![X₀, X₁] : Fin 2 → _ → OneFormVal 𝔤) i (a, ω))) := by
    obtain ⟨H, hH, hlim, _⟩ := hLimit hρ hχsmooth hχ hSupp ε (N i) (hN i) a.1 a.1.2 a.2
    have hEq : H = F i a :=
      funext fun j => Subtype.ext (Lp.ext ((hH j).trans (hRows i a j).symm))
    rw [hEq] at hlim
    filter_upwards [hlim ha, hXAe i a] with ω hl hx
    rw [hx]
    exact hl
  -- Coordinatewise transfer of the scalar quadratic band at one position.
  have hCoord (ij : ι × ι) (x : Torus2) :
      ∃ Qs : ℝ × Ω → ℝ, Measurable Qs ∧
        (∀ s : Icc (0 : ℝ) T, 0 < (s : ℝ) →
          (fun ω => (e.tensorProduct e).repr (Q ((s, x), ω)) ij) =ᵐ[P]
            fun ω => Qs ((s : ℝ), ω)) ∧
        (∀ t ∈ Icc (0 : ℝ) T, ∀ p : ℝ, 1 ≤ p →
          MemLp (fun ω => Qs (t, ω)) (ENNReal.ofReal p) P ∧
          eLpNorm (fun ω => Qs (t, ω)) (ENNReal.ofReal p) P ≤
            ENNReal.ofReal (24 * p * Real.sqrt M)) ∧
        ∀ {l r : ℝ}, 0 ≤ l → l ≤ r → r ≤ T →
          (∀ᵐ ω ∂P, IntervalIntegrable (fun t => Qs (t, ω)) volume l r) ∧
          ∀ p : ℝ, 1 ≤ p →
            MemLp (fun ω => ∫ t in l..r, Qs (t, ω)) (ENNReal.ofReal p) P ∧
            eLpNorm (fun ω => ∫ t in l..r, Qs (t, ω)) (ENNReal.ofReal p) P ≤
              ENNReal.ofReal (24 * p * Real.sqrt ((r - l) * min (r - l) (2 * R) * M)) := by
    obtain ⟨Xs, Qs, _, hMQs, hRaw, hFixed, hIntv⟩ :=
      hScalar hρ hχsmooth hχ hSupp ε N hN (fun _ => x) ![e ij.1, e ij.2]
    refine ⟨Qs, hMQs, fun s hs => ?_, fun t ht p hp => ?_, fun hl hlr hr => ?_⟩
    · have hX (k : Fin 2) :
          (fun ω => (![X₀, X₁] : Fin 2 → _ → OneFormVal 𝔤) k ((s, x), ω)) =ᵐ[P]
            fun ω => Xs k ((s : ℝ), ω) := by
        filter_upwards [hLink k (s, x) hs, hRaw k s ⟨hs, s.2.2⟩] with ω h₁ h₂
        exact tendsto_nhds_unique h₁ h₂
      filter_upwards [ae_repr_centeredTensor_eq e (hInt (s, x)) (hX 0) (hX 1) ij]
        with ω hω
      rw [hCenter (s, x) ω]
      exact hω.trans ((hFixed s s.2).1 ω).symm
    · simpa only [M, G, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        e.norm_eq_one, one_pow, one_mul] using (hFixed t ht).2 p hp
    · obtain ⟨hii, hmom⟩ := hIntv hl hlr hr
      refine ⟨hii, fun p hp => ?_⟩
      simpa only [M, G, R, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        e.norm_eq_one, one_pow, one_mul] using hmom p hp
  have hInterval :
    ∀ (x : Torus2) {l r : ℝ}, 0 ≤ l → l ≤ r → r ≤ T →
      let f (t : ℝ) (ω : Ω) := Q ((projIcc (0 : ℝ) T hI.1.1.le t, x), ω)
      (∀ᵐ ω ∂P, IntervalIntegrable (fun t => f t ω) volume l r) ∧
      ∀ p : ℝ, 1 ≤ p →
        MemLp (fun ω => ∫ t in l..r, f t ω) (ENNReal.ofReal p) P ∧
        eLpNorm (fun ω => ∫ t in l..r, f t ω) (ENNReal.ofReal p) P ≤
          (Module.finrank ℝ (OneFormVal 𝔤) ^ 2 : ℕ) *
            ENNReal.ofReal (24 * p * Real.sqrt ((r - l) * min (r - l) (2 * R) * M)) := by
    intro x l r hl hlr hr f
    let zmap (z : ℝ × Ω) : (Icc (0 : ℝ) T × Torus2) × Ω :=
      ((projIcc (0 : ℝ) T hI.1.1.le z.1, x), z.2)
    have hzmap : Measurable zmap :=
      ((continuous_projIcc.measurable.comp measurable_fst).prodMk measurable_const).prodMk
        measurable_snd
    let c (ij : ι × ι) (z : ℝ × Ω) := (e.tensorProduct e).repr (Q (zmap z)) ij
    have hc (ij : ι × ι) : Measurable (c ij) := by
      simp only [c, OrthonormalBasis.repr_apply_apply]
      exact ((innerSL ℝ ((e.tensorProduct e) ij)).continuous.measurable.comp hQ).comp hzmap
    have hScalarIJ (ij : ι × ι) : ∃ d : ℝ × Ω → ℝ, Measurable d ∧
        (∀ t ∈ Ioc l r, (fun ω => c ij (t, ω)) =ᵐ[P] fun ω => d (t, ω)) ∧
        (∀ᵐ ω ∂P, IntervalIntegrable (fun t => d (t, ω)) volume l r) ∧
        ∀ p : ℝ, 1 ≤ p →
          MemLp (fun ω => ∫ t in l..r, d (t, ω)) (ENNReal.ofReal p) P ∧
          eLpNorm (fun ω => ∫ t in l..r, d (t, ω)) (ENNReal.ofReal p) P ≤
            ENNReal.ofReal (24 * p * Real.sqrt ((r - l) * min (r - l) (2 * R) * M)) := by
      obtain ⟨Qs, hQs, hRel, _, hIntv⟩ := hCoord ij x
      obtain ⟨hii, hmom⟩ := hIntv hl hlr hr
      refine ⟨Qs, hQs, fun t ht => ?_, hii, hmom⟩
      have ht' : t ∈ Icc (0 : ℝ) T := ⟨hl.trans ht.1.le, ht.2.trans hr⟩
      have hval : ((projIcc (0 : ℝ) T hI.1.1.le t : Icc (0 : ℝ) T) : ℝ) = t :=
        congrArg Subtype.val (projIcc_of_mem hI.1.1.le ht')
      have h := hRel (projIcc (0 : ℝ) T hI.1.1.le t) (by rw [hval]; exact hl.trans_lt ht.1)
      rw [hval] at h
      exact h
    choose d hd hcd hInt' hMom using hScalarIJ
    have hReconstruct (t : ℝ) (ω : Ω) :
        orthonormalTensorOfCoeffs e e (fun ij => c ij (t, ω)) = f t ω := by
      change (e.tensorProduct e).repr.symm
        (WithLp.toLp 2 (fun ij => (e.tensorProduct e).repr (Q (zmap (t, ω))) ij)) =
          Q (zmap (t, ω))
      exact (e.tensorProduct e).repr.symm_apply_apply (Q (zmap (t, ω)))
    obtain ⟨hIntTensor, hMomTensor⟩ := intervalIntegral_orthonormalTensorOfCoeffs_eLpNorm_le
      e e hlr c d hc hd hcd hInt'
    refine ⟨by simpa only [hReconstruct] using hIntTensor, fun p hp => ?_⟩
    have hp' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
    simpa only [hReconstruct, ι, Fintype.card_fin, pow_two] using
      hMomTensor hp' (fun ij => (hMom ij p hp).1) (fun ij => (hMom ij p hp).2)
  refine ⟨F, ![X₀, X₁], Q, hF, hRows, Fin.forall_fin_two.2 ⟨hX₀, hX₁⟩, hQ, hXAe,
    hInt, hCenter, hCoords, hLink, ?_, hInterval, ?_⟩
  · -- Fixed positive time: recombine the coordinates.
    intro a ha p hp
    have hCo (ij : ι × ι) :
        MemLp (fun ω => (e.tensorProduct e).repr (Q (a, ω)) ij) (ENNReal.ofReal p) P ∧
        eLpNorm (fun ω => (e.tensorProduct e).repr (Q (a, ω)) ij) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (24 * p * Real.sqrt M) := by
      obtain ⟨Qs, _, hRel, hMom, _⟩ := hCoord ij a.2
      have h := hRel a.1 ha
      obtain ⟨hm, hn⟩ := hMom a.1 a.1.2 p hp
      exact ⟨hm.ae_eq h.symm, (eLpNorm_congr_ae h).le.trans hn⟩
    have hp' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
    have hSum := memLp_eLpNorm_orthonormalTensorOfCoeffs_le hp' e e
      (fun ij ω => (e.tensorProduct e).repr (Q (a, ω)) ij)
      (fun ij => (hCo ij).1) (fun ij => (hCo ij).2)
    have hEq : (fun ω => orthonormalTensorOfCoeffs e e
        (fun ij => (e.tensorProduct e).repr (Q (a, ω)) ij)) = fun ω => Q (a, ω) := by
      funext ω
      change (e.tensorProduct e).repr.symm (WithLp.toLp 2
        (fun ij => (e.tensorProduct e).repr (Q (a, ω)) ij)) = Q (a, ω)
      exact (e.tensorProduct e).repr.symm_apply_apply (Q (a, ω))
    rw [hEq] at hSum
    simpa only [ι, Fintype.card_fin, pow_two] using hSum
  · intro l r hl hlr hr rSpace p hrSpace hp hSpace
    let Bnd := OneFormVal 𝔤 ⊗[ℝ] OneFormVal 𝔤
    let : CompleteSpace Bnd := FiniteDimensional.complete ℝ Bnd
    let zmap (z : (Torus2 × Ω) × ℝ) : (Icc (0 : ℝ) T × Torus2) × Ω :=
      ((projIcc (0 : ℝ) T hI.1.1.le z.2, z.1.1), z.1.2)
    have hzmap : Measurable zmap :=
      ((continuous_projIcc.measurable.comp measurable_snd).prodMk
        (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst)
    let f (x : Torus2) (ω : Ω) : Bnd :=
      ∫ t in l..r, Q ((projIcc (0 : ℝ) T hI.1.1.le t, x), ω)
    have hf : Measurable (Function.uncurry f) := by
      change Measurable (fun z : Torus2 × Ω =>
        ∫ t in l..r, Q (zmap (z, t)))
      simp_rw [intervalIntegral.integral_of_le hlr]
      exact ((hQ.comp hzmap).stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Ioc l r))).measurable
    exact eLpNorm_mixed_spatial_le hf hrSpace hSpace ENNReal.ofReal_ne_top
      (fun x => ((hInterval x hl hlr hr).2 p hp).2)

end CurvatureBand

end YangMillsGlobal

end
