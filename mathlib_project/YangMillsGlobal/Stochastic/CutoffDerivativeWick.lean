/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffDerivativeWickRows

import YangMillsGlobal.Stochastic.CylindricalTimeLocalization
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
import YangMillsGlobal.Stochastic.WickBandSum
import YangMillsGlobal.Stochastic.CylindricalKernelChaining
import YangMillsGlobal.Stochastic.WickTimeHolder
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.YMFlow.TorusCalculus
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Interval and resonance estimates for the centered derivative cubic -/

public section

open ENNReal Filter MeasureTheory Set
open ENNReal (ofReal)
open scoped ENNReal InnerProductSpace NNReal TensorProduct Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

section Interval

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E}

omit [FiniteDimensional ℝ E] in
private theorem inner_eq_zero_of_past_and_lag {f g : cylindricalIntervalClosure E}
    {s t R : ℝ}
    (hf : ∀ᵐ z ∂(volume : Measure (ℝ × Torus2)),
      s < z.1 → (f : Lp E 2 volume) z = 0)
    (hg : ∀ᵐ z ∂(volume : Measure (ℝ × Torus2)),
      R < t - z.1 → (g : Lp E 2 volume) z = 0)
    (hgap : R < t - s) : inner ℝ f g = 0 := by
  change inner ℝ (f : Lp E 2 (volume : Measure (ℝ × Torus2)))
    (g : Lp E 2 (volume : Measure (ℝ × Torus2))) = 0
  rw [L2.inner_def, ← integral_zero (α := ℝ × Torus2) (G := ℝ) (μ := volume)]
  apply integral_congr_ae
  filter_upwards [hf, hg] with z hzf hzg
  by_cases hz : s < z.1
  · rw [hzf hz, inner_zero_left]
  · rw [hzg (hgap.trans_le (sub_le_sub_left (le_of_not_gt hz) t)), inner_zero_right]

/-- Internal. The covariance of two cubic rows vanishes beyond the last lag width when
all three earlier rows lie in the past of the earlier terminal time. -/
theorem cutoffWick_inner_eq_zero_of_lag
    (hW : IsCylindricalWiener 𝓕 P W) (f g h a b c : cylindricalIntervalClosure E)
    {s t R : ℝ} (hgap : R < t - s)
    (hf : ∀ᵐ z ∂(volume : Measure (ℝ × Torus2)),
      s < z.1 → (f : Lp E 2 volume) z = 0)
    (hg : ∀ᵐ z ∂(volume : Measure (ℝ × Torus2)),
      s < z.1 → (g : Lp E 2 volume) z = 0)
    (hh : ∀ᵐ z ∂(volume : Measure (ℝ × Torus2)),
      s < z.1 → (h : Lp E 2 volume) z = 0)
    (hc : ∀ᵐ z ∂(volume : Measure (ℝ × Torus2)),
      R < t - z.1 → (c : Lp E 2 volume) z = 0) :
    inner ℝ (wickCubicLp hW f g h) (wickCubicLp hW a b c) = 0 :=
  cutoffWick_inner_eq_zero_of_last_row hW f g h a b c
    (inner_eq_zero_of_past_and_lag hf hc hgap) (inner_eq_zero_of_past_and_lag hg hc hgap)
    (inner_eq_zero_of_past_and_lag hh hc hgap)

/-- Internal. The lag orthogonality also holds for two Bochner integrals of cubic rows
when every cross-pairing has the same earlier past and later lag restrictions. -/
theorem cutoffWick_inner_integrals_eq_zero
    (hW : IsCylindricalWiener 𝓕 P W) {A D : Type*} [MeasurableSpace A] [MeasurableSpace D]
    {μ : Measure A} {ν : Measure D}
    (f g h : A → cylindricalIntervalClosure E) (d e i : D → cylindricalIntervalClosure E)
    (hA : Integrable (fun a => wickCubicLp hW (f a) (g a) (h a)) μ)
    (hD : Integrable (fun b => wickCubicLp hW (d b) (e b) (i b)) ν)
    {s t R : ℝ} (hgap : R < t - s)
    (hPast : ∀ᵐ a ∂μ, ∀ᵐ z ∂(volume : Measure (ℝ × Torus2)), s < z.1 →
      (f a : Lp E 2 volume) z = 0 ∧ (g a : Lp E 2 volume) z = 0 ∧
        (h a : Lp E 2 volume) z = 0)
    (hLag : ∀ᵐ b ∂ν, ∀ᵐ z ∂(volume : Measure (ℝ × Torus2)),
      R < t - z.1 → (i b : Lp E 2 volume) z = 0) :
    inner ℝ (∫ a, wickCubicLp hW (f a) (g a) (h a) ∂μ)
      (∫ b, wickCubicLp hW (d b) (e b) (i b) ∂ν) = 0 := by
  rw [real_inner_comm, ← integral_inner hA]
  apply integral_eq_zero_of_ae
  filter_upwards [hPast] with a ha
  rw [real_inner_comm, ← integral_inner hD]
  apply integral_eq_zero_of_ae
  filter_upwards [hLag] with b hb
  exact cutoffWick_inner_eq_zero_of_lag hW _ _ _ _ _ _ hgap
    (ha.mono fun _ hz hp => (hz hp).1)
    (ha.mono fun _ hz hp => (hz hp).2.1)
    (ha.mono fun _ hz hp => (hz hp).2.2) hb

/-- Internal. Integrating third-chaos sections with covariance supported in a time band
gives the interval overlap gain and retains cubic moment growth. -/
theorem cutoffWick_interval_moment (hW : IsCylindricalWiener 𝓕 P W)
    {a b R B : ℝ} (hab : a ≤ b) (hR : 0 ≤ R) (hB : 0 ≤ B)
    {V : ℝ → Lp ℝ 2 P} (hV : IntegrableOn V (Ioc a b) volume)
    (hChaos : ∀ t ∈ Ioc a b, V t ∈ thirdChaos hW)
    {X : ℝ × Ω → ℝ} (hX : Measurable X)
    (hEq : ∀ t ∈ Ioc a b, (fun ω => X (t, ω)) =ᵐ[P] V t)
    (hNorm : ∀ t ∈ Ioc a b, ‖V t‖ ≤ B)
    (hCov : ∀ s ∈ Ioc a b, ∀ t ∈ Ioc a b, R < |t - s| → inner ℝ (V s) (V t) = 0) :
    (∀ᵐ ω ∂P, IntervalIntegrable (fun t => X (t, ω)) volume a b) ∧
      ∀ p : ℝ, 2 ≤ p →
        MemLp (fun ω => ∫ t in a..b, X (t, ω)) (ofReal p) P ∧
        eLpNorm (fun ω => ∫ t in a..b, X (t, ω)) (ofReal p) P ≤
          ofReal (192 * p ^ (3 / 2 : ℝ) *
            (Real.sqrt ((b - a) * min (b - a) (2 * R)) * B)) := by
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  let U : Lp ℝ 2 P := ∫ t, V t ∂μ
  have hAE : ∀ᵐ t ∂μ, (fun ω => X (t, ω)) =ᵐ[P] V t :=
    (ae_restrict_mem measurableSet_Ioc).mono hEq
  obtain ⟨hProd, he⟩ := integrable_and_ae_integral_eq_integral_Lp_two_of_joint hV hX hAE
  have hUE : (fun ω => ∫ t in a..b, X (t, ω)) =ᵐ[P] U := by
    simpa only [intervalIntegral.integral_of_le hab] using he
  have hU := integral_mem_thirdChaos hW hV ((ae_restrict_mem measurableSet_Ioc).mono hChaos)
  have hSquare : ‖U‖ ^ 2 ≤ (b - a) * min (b - a) (2 * R) * B ^ 2 :=
    norm_setIntegral_Ioc_sq_le_of_inner_eq_zero hab hR (sq_nonneg _) hV
      (fun t ht => pow_le_pow_left₀ (norm_nonneg _) (hNorm t ht) 2) hCov
  have hnonneg : 0 ≤ (b - a) * min (b - a) (2 * R) :=
    mul_nonneg (sub_nonneg.mpr hab) (le_min (sub_nonneg.mpr hab) (by positivity))
  have hBnd : ‖U‖ ≤ Real.sqrt ((b - a) * min (b - a) (2 * R)) * B := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hB)).mp
    rwa [mul_pow, Real.sq_sqrt hnonneg]
  refine ⟨hProd.prod_left_ae.mono fun _ h =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 h, fun p hp => ?_⟩
  have hMoment := (eLpNorm_le_of_mem_thirdChaos hW hU hp).trans
    (ofReal_le_ofReal (mul_le_mul_of_nonneg_left hBnd (by positivity)))
  rw [← eLpNorm_congr_ae hUE] at hMoment
  exact ⟨memLp_iff.2 (hMoment.trans_lt ofReal_lt_top), hMoment⟩

end Interval

/-- Internal. The interval overlap bound interpolates to the increment exponent
used by the negative temporal norm. -/
theorem cutoffWick_interval_overlap_le {d R α : ℝ} (hd : 0 ≤ d) (hR : 0 ≤ R)
    (hα : 0 ≤ α) (hα' : α ≤ 1 / 2) :
    Real.sqrt (d * min d R) ≤ d ^ (1 - α) * R ^ α := by
  have hm : 0 ≤ min d R := le_min hd hR
  have he : (1 / 2 - α : ℝ) + α = 1 / 2 := by ring
  have he' : (1 / 2 : ℝ) + (1 / 2 - α) = 1 - α := by ring
  have hm' : (min d R) ^ (1 / 2 : ℝ) = (min d R) ^ (1 / 2 - α) * (min d R) ^ α := by
    rw [← Real.rpow_add' hm (by linarith), he]
  rw [Real.sqrt_eq_rpow, Real.mul_rpow hd hm, hm', ← mul_assoc]
  calc
    _ ≤ (d ^ (1 / 2 : ℝ) * d ^ (1 / 2 - α)) * R ^ α := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hm (min_le_left _ _) (sub_nonneg.mpr hα')) (Real.rpow_nonneg hd _))
        (Real.rpow_le_rpow hm (min_le_right _ _) hα)
        (Real.rpow_nonneg hm _) (mul_nonneg (Real.rpow_nonneg hd _) (Real.rpow_nonneg hd _))
    _ = _ := by rw [← Real.rpow_add' hd (by linarith), he']

/-- Internal. In a resonant pair, the L² kernel gain at the largest inner scale combines
with the interval gain of the outer scale to give decay in all four scales. -/
theorem cutoffWick_resonance_decay {A L θ κ : ℝ}
    (hA : 1 ≤ A) (hL : 1 ≤ L) (hθ : 0 ≤ θ)
    (hβ : 0 ≤ 1 - 2 * (θ - κ)) (hres : L ^ (1 - θ) ≤ A) :
    A⁻¹ * L ^ (1 - 2 * (θ - κ)) ≤ (max A L) ^ (-θ + 2 * κ) := by
  let M := max A L
  have hM : 0 < M := zero_lt_one.trans_le (hA.trans (le_max_left _ _))
  have hMA : M ^ (1 - θ) ≤ A := by
    rcases le_total A L with h | h
    · simpa only [M, max_eq_right h] using hres
    · simpa only [M, max_eq_left h] using
        Real.rpow_le_self_of_one_le hA (show 1 - θ ≤ 1 by linarith)
  calc
    A⁻¹ * L ^ (1 - 2 * (θ - κ)) ≤ (M ^ (1 - θ))⁻¹ * M ^ (1 - 2 * (θ - κ)) :=
      mul_le_mul (inv_anti₀ (Real.rpow_pos_of_pos hM _) hMA)
        (Real.rpow_le_rpow (zero_le_one.trans hL) (le_max_right _ _) hβ)
        (Real.rpow_nonneg (zero_le_one.trans hL) _) (by positivity)
    _ = M ^ (-θ + 2 * κ) := by
      rw [← Real.rpow_neg hM.le, ← Real.rpow_add hM]
      congr 1
      ring

/-- Internal. Geometric decay in the maximum of the four band indices is summable
with a bound that also applies to its restriction to the resonance set. -/
theorem cutoffWick_tsum_pow_max_four_le {q : ℝ≥0∞} (hq : q < 1) :
    (∑' j : ℕ × ℕ × ℕ × ℕ, (q ^ 4) ^ max j.1 (max j.2.1 (max j.2.2.1 j.2.2.2))) ≤
      ((1 - q)⁻¹) ^ 4 ∧ ((1 - q)⁻¹) ^ 4 ≠ ∞ := by
  have hg : (∑' j : ℕ, q ^ j) = (1 - q)⁻¹ := ENNReal.tsum_geometric _
  refine ⟨?_, ENNReal.pow_ne_top (hg ▸ (tsum_geometric_lt_top.mpr hq).ne)⟩
  calc
    _ ≤ ∑' j : ℕ × ℕ × ℕ × ℕ, q ^ j.1 * (q ^ j.2.1 * (q ^ j.2.2.1 * q ^ j.2.2.2)) := by
      apply tsum_le_tsum
      intro j
      change (q ^ 4) ^ max j.1 (max j.2.1 (max j.2.2.1 j.2.2.2)) ≤
        q ^ j.1 * (q ^ j.2.1 * (q ^ j.2.2.1 * q ^ j.2.2.2))
      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      apply pow_le_pow_of_le_one zero_le hq.le
      omega
    _ = _ := by
      have h₂ : (∑' j : ℕ × ℕ, q ^ j.1 * q ^ j.2) = ((1 - q)⁻¹) ^ 2 := by
        rw [tsum_prod' (f := fun j : ℕ × ℕ => q ^ j.1 * q ^ j.2)]
        simp_rw [ENNReal.tsum_mul_left, hg, ENNReal.tsum_mul_right, hg, pow_two]
      have h₃ : (∑' j : ℕ × ℕ × ℕ, q ^ j.1 * (q ^ j.2.1 * q ^ j.2.2)) =
          ((1 - q)⁻¹) ^ 3 := by
        rw [tsum_prod' (f := fun j : ℕ × ℕ × ℕ => q ^ j.1 * (q ^ j.2.1 * q ^ j.2.2))]
        simp_rw [ENNReal.tsum_mul_left, h₂, ENNReal.tsum_mul_right, hg]
        exact (pow_succ' _ 2).symm
      rw [tsum_prod' (f := fun j : ℕ × ℕ × ℕ × ℕ =>
        q ^ j.1 * (q ^ j.2.1 * (q ^ j.2.2.1 * q ^ j.2.2.2)))]
      simp_rw [ENNReal.tsum_mul_left, h₃, ENNReal.tsum_mul_right, hg]
      exact (pow_succ' _ 3).symm

section Cutoff

universe u

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ} {Ω : Type u} [MeasurableSpace Ω]

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₂" => Y ⊗[ℝ] Y
local notation "Z" => ℝ × Torus2
local notation "Cover" => Fin 2 → ℝ

/-- Internal. The actual outer derivative band has a joint Wiener row realization with
the order-one variance and lag support used in the centered cubic. -/
theorem eventually_exists_cutoffDerivative_outerRows (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ C > (0 : ℝ),
      ∀ {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω) {ϰ T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → (hI : I.Admissible C₀ ϰ T₀) →
        ∀ (m j : ℕ) (l : Fin 2) (x : Torus2),
          letI : IsProbabilityMeasure I.P := hI.1
          let N := (2 : ℝ) ^ j
          ∃ F : ℝ → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y,
            (∀ i, ContinuousOn (fun t => F t i) (Icc 0 I.T)) ∧
            (∀ t ∈ Icc 0 I.T, ∀ i, ‖F t i‖ ^ 2 ≤ C * (I.T ^ (-deltaLossOf ϰ) * N) ^ 2) ∧
            (∀ t ∈ Icc 0 I.T, ∀ i, ∀ᵐ z ∂(volume : Measure (ℝ × Torus2)),
              t - z.1 ∉ Icc 0 (16 * (N ^ 2)⁻¹) → (F t i : Lp Y 2 volume) z = 0) ∧
            ∀ t ∈ Ioc 0 I.T,
              (fun ω => covD (yAct S) (I.B t) l ((I.D ϰ ω m).ansatz.linear j t) x) =ᵐ[I.P]
                hI.2.1.cylindricalVectorIntegral (F t) := by
  filter_upwards [eventually_exists_cutoffLinearWord_rows_bound S hχ] with C₀ hC₀
  obtain ⟨C, hC, hRows⟩ := hC₀
  refine ⟨C, hC, ?_⟩
  intro Ω _ I ϰ T₀ hT₀ hκ hκ₁ hI m j l x N
  obtain ⟨F, hF, hNorm, hSupp, hEq⟩ := hRows I hT₀ hκ hκ₁ hI m j [some l]
    (by change 1 ≤ 13; decide) x
  refine ⟨F, hF, ?_, hSupp, hEq⟩
  intro t ht i
  simpa only [show parabolicOrder [some l] = 1 from rfl, pow_one] using hNorm t ht i

/-- Internal. The actual derivative triple is a finite resonance sum at every fixed cutoff. -/
theorem derivativeTriple_eq_finsetSum (I : Inputs S χ Ω) (ϰ : ℝ) (hθ : thetaOf ϰ ≤ 1 / 2)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (m : ℕ) (a b c : Ω) (t : ℝ) (x : Torus2) :
    let d := fun j : ℕ => (2 : ℝ) ^ j
    let R := {v : ℕ × ℕ // lowDyadicScale I.T ≤ d v.1 ∧ lowDyadicScale I.T ≤ d v.2 ∧
      ¬ d v.1 ≤ (d v.2) ^ (1 - thetaOf ϰ) ∧ ¬ d v.2 ≤ (d v.1) ^ (1 - thetaOf ϰ)}
    let A := ((Finset.range (2 * (m + 1) + 1)) ×ˢ (Finset.range (m + 2))).preimage
      (Subtype.val : R → ℕ × ℕ) Subtype.val_injective.injOn
    let f := fun s y => Q (I.L a m s y) (covD (yAct S) (I.B s) k (I.L b m s) y)
    derivativeTriple I ϰ Q k l m a b c t x = ∑ v ∈ A,
      dyadicDuhamel (yKernel I.q I.p) χ (d v.1.1) f t x ⊗ₜ[ℝ]
        covD (yAct S) (I.B t) l ((I.D ϰ c m).ansatz.linear v.1.2 t) x := by
  intro d R A f
  unfold derivativeTriple
  apply tsum_eq_sum
  intro v hv
  have hcap : m + 1 < v.1.2 := by
    by_contra! hj
    have h := lt_of_not_ge v.property.2.2.2
    change ((2 : ℝ) ^ v.1.1) ^ (1 - thetaOf ϰ) < (2 : ℝ) ^ v.1.2 at h
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast] at h
    have ha := (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h
    have hb : (0 : ℝ) ≤ v.1.1 := Nat.cast_nonneg _
    have hc : (v.1.2 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast hj
    have hd : (v.1.1 : ℝ) ≤ (2 * (m + 1) : ℕ) := by
      push_cast
      push_cast at hc
      nlinarith only [ha, hc, mul_nonneg hb (sub_nonneg.mpr hθ)]
    have hi : v.1.1 ≤ 2 * (m + 1) := by exact_mod_cast hd
    exact hv (by
      simp [A, Nat.lt_succ_of_le hi, Nat.lt_succ_of_le hj])
  have hz : (I.D ϰ c m).ansatz.linear v.1.2 t = 0 := by
    funext y
    simp [Inputs.D, makeEnhancedData, EnhancedAnsatz.linear, not_le_of_gt hcap]
  rw [hz]
  simp [covD, torusPartial]

/-- Internal. The actual value and its first derivative equal their finite band sums. -/
theorem ae_cutoffDerivative_fullSum_eq (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128) (hκ : 0 < kappaOf ϰ)
    (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀) :
    ∀ᵐ ω ∂I.P, ∀ m t, t ∈ Ioc 0 I.T → ∀ x k,
      I.L ω m t x = ∑ j ∈ cappedScales I.T (m + 1), (I.D ϰ ω m).ansatz.linear j t x ∧
      covD (yAct S) (I.B t) k (I.L ω m t) x =
        ∑ j ∈ cappedScales I.T (m + 1),
          covD (yAct S) (I.B t) k ((I.D ϰ ω m).ansatz.linear j t) x := by
  obtain ⟨_, _, hReal⟩ := ae_cutoffLinearRealizations I hχ hT₀ hκ hκ₁ hI
  filter_upwards [hReal] with ω hω m t ht x k
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let A (j : ℕ) := (I.D ϰ ω m).ansatz.linear j
  let s := cappedScales I.T (m + 1)
  let U : Set (ℝ × (Fin 2 → ℝ)) := Ioc 0 I.T ×ˢ univ
  have hz : (t, ξ) ∈ U := ⟨ht, mem_univ _⟩
  have hLin (x : Torus2) : I.L ω m t x = ∑ j ∈ s, A j t x := by
    unfold Inputs.L cutoffLinearSum linSum
    exact Finset.sum_congr rfl fun j _ => (cutoffLinear_eq_raw I hχ hI.2.2.2.1 ϰ ω m j t x).symm
  have hDer (j : ℕ) :
      HasFDerivAt (fun y : Fin 2 → ℝ => A j t (torusProj y))
        ((fderivWithin ℝ (fun z : ℝ × (Fin 2 → ℝ) => A j z.1 (torusProj z.2)) U (t, ξ)).comp
          ((0 : (Fin 2 → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)))) ξ := by
    have hDiff := ((hω m j).1.differentiableOn (by simp) (t, ξ) hz).hasFDerivWithinAt
    exact hDiff.comp_hasFDerivAt ξ ((hasFDerivAt_const t ξ).prodMk (hasFDerivAt_id ξ))
      (Eventually.of_forall fun y => (show (t, y) ∈ U from ⟨ht, mem_univ _⟩))
  have hSum := HasFDerivAt.fun_sum (u := s) (fun j _ => hDer j)
  have he : I.L ω m t ∘ torusProj = fun y => ∑ j ∈ s, A j t (torusProj y) :=
    funext fun y => hLin (torusProj y)
  have hDiff : DifferentiableAt ℝ (I.L ω m t ∘ torusProj) ξ := he ▸ hSum.differentiableAt
  refine ⟨hLin _, ?_⟩
  rw [covD, torusPartial_torusProj hDiff, he, hSum.fderiv, sum_apply, hLin, map_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd : DifferentiableAt ℝ (A j t ∘ torusProj) ξ := (hDer j).differentiableAt
  change _ = covD (yAct S) (I.B t) k (A j t) (torusProj ξ)
  rw [covD, torusPartial_torusProj hd]
  have he' := (hDer j).fderiv
  change fderiv ℝ (A j t ∘ torusProj) ξ = _ at he'
  rw [he']

/-- Internal. Uniform sixth moments of joint sections give a joint sixth moment. -/
theorem memLp_six_prod_of_uniform {A E Ω : Type*} [MeasurableSpace A]
    [MeasurableSpace Ω] [NormedAddCommGroup E] {μ : Measure A} [IsFiniteMeasure μ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {F : A × Ω → E} (hF : StronglyMeasurable F) {C : ℝ≥0∞} (hC : C < ⊤)
    (hS : ∀ᵐ a ∂μ, eLpNorm (fun ω => F (a, ω)) 6 P ≤ C) : MemLp F 6 (μ.prod P) := by
  have hpow (x : ℝ≥0∞) : x ^ (6 : ℝ) = x ^ (6 : ℕ) := ENNReal.rpow_natCast x 6
  have he (a : A) : (eLpNorm (fun ω => F (a, ω)) 6 P) ^ 6 =
      ∫⁻ ω, ‖F (a, ω)‖ₑ ^ (6 : ℕ) ∂P := by
    have ha : StronglyMeasurable (fun ω => F (a, ω)) :=
      hF.comp_measurable (measurable_prodMk_left (x := a))
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) ha.aestronglyMeasurable,
      ENNReal.toReal_ofNat, ← ENNReal.rpow_mul_natCast]
    norm_num [hpow]
  apply memLp_iff.2
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hF.aestronglyMeasurable,
    ENNReal.toReal_ofNat]
  simp only [hpow]
  apply ENNReal.rpow_lt_top_of_nonneg (by norm_num)
  apply ne_of_lt
  rw [lintegral_prod _ (hF.enorm.pow_const (6 : ℕ)).aemeasurable]
  refine (lintegral_mono_ae (g := fun _ => C ^ (6 : ℕ)) ?_).trans_lt ?_
  · filter_upwards [hS] with a ha
    rw [← he]
    exact pow_le_pow_left' ha 6
  · rw [lintegral_const]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top hC) (measure_lt_top μ univ)

/-- Internal. At fixed cutoff the full value and first covariant derivative have joint
versions in sixth moment on the source slab, agreeing with the pathwise fields there. -/
theorem eventually_exists_cutoffDerivative_jointLinear_memLp_six (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω) {ϰ T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → I.Admissible C₀ ϰ T₀ →
        ∀ (m : ℕ) (k : Fin 2),
          let D := Ioc (0 : ℝ) I.T ×ˢ (univ : Set Torus2)
          let μ := (volume : Measure Z).restrict D
          ∃ X Y' : Z × Ω → Y, StronglyMeasurable X ∧ StronglyMeasurable Y' ∧
            MemLp X 6 (μ.prod I.P) ∧ MemLp Y' 6 (μ.prod I.P) ∧
            ∀ᵐ ω ∂I.P, ∀ z ∈ D,
              X (z, ω) = I.L ω m z.1 z.2 ∧
              Y' (z, ω) = covD (yAct S) (I.B z.1) k (I.L ω m z.1) z.2 := by
  classical
  filter_upwards [eventually_exists_cutoffLinearWord_rows_bound S hχ] with C₀ hData
  obtain ⟨C, hC, hRows⟩ := hData
  intro Ω _ I ϰ T₀ hT₀ hκ hκ₁ hI m k D μ
  let : IsProbabilityMeasure I.P := hI.1
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨X, Y', hXm, hYm, hEq⟩ := exists_joint_cutoffLinearSum_covD I hχ hT₀ hκ hκ₁ hI m
  let D' := {p : Z × Ω | p.1 ∈ D}
  have hD : MeasurableSet D := measurableSet_Ioc.prod MeasurableSet.univ
  have hD' : MeasurableSet D' := measurable_fst hD
  let f (p : D') : Ω × (Ioc (0 : ℝ) I.T × Torus2) :=
    (p.1.2, ⟨p.1.1.1, p.2.1⟩, p.1.1.2)
  have hf : Measurable f := by
    have hm : Measurable ((↑) : D' → Z × Ω) := measurable_subtype_coe
    exact (measurable_snd.comp hm).prodMk
      (((measurable_fst.comp (measurable_fst.comp hm)).subtype_mk).prodMk
        (measurable_snd.comp (measurable_fst.comp hm)))
  let X' (p : Z × Ω) : Y := if hp : p ∈ D' then X (f ⟨p, hp⟩) else 0
  let V' (p : Z × Ω) : Y := if hp : p ∈ D' then Y' k (f ⟨p, hp⟩) else 0
  have hX' : StronglyMeasurable X' := by
    have h : Measurable X' := (hXm.measurable.comp hf).dite (g := fun _ => 0) measurable_const hD'
    exact h.stronglyMeasurable
  have hV' : StronglyMeasurable V' := by
    have h : Measurable V' := ((hYm k).measurable.comp hf).dite
      (g := fun _ => 0) measurable_const hD'
    exact h.stronglyMeasurable
  have hE : ∀ᵐ ω ∂I.P, ∀ z ∈ D, X' (z, ω) = I.L ω m z.1 z.2 ∧
      V' (z, ω) = covD (yAct S) (I.B z.1) k (I.L ω m z.1) z.2 := by
    filter_upwards [hEq] with ω hω z hz
    have hz' : (z, ω) ∈ D' := hz
    exact ⟨(dite_eq_left hz').trans (hω ⟨⟨z.1, hz.1⟩, z.2⟩).1,
      (dite_eq_left hz').trans ((hω ⟨⟨z.1, hz.1⟩, z.2⟩).2 k)⟩
  let : IsFiniteMeasure μ := by
    have he : μ = (volume.restrict (Ioc 0 I.T)).prod (volume : Measure Torus2) :=
      by
        dsimp only [μ, D]
        rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
    let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 I.T)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ofReal_lt_top⟩
    rw [he]
    infer_instance
  let A := cappedScales I.T (m + 1)
  let K (j : ℕ) := I.T ^ (-deltaLossOf ϰ) * ((2 : ℝ) ^ j)
  let M (j : ℕ) := ofReal (Real.sqrt ((6 + 2) * (Module.finrank ℝ Y : ℝ) * (C * K j ^ 2)))
  have hM : (∑ j ∈ A, M j) < ⊤ :=
    ENNReal.sum_lt_top.2 fun j _ => ofReal_lt_top
  have hNorm (z : Z) (hz : z ∈ D) (j : ℕ) (i : Option (Fin 2)) :
      eLpNorm (fun ω => i.elim ((I.D ϰ ω m).ansatz.linear j z.1 z.2)
        (fun i => covD (yAct S) (I.B z.1) i ((I.D ϰ ω m).ansatz.linear j z.1) z.2))
        6 I.P ≤ M j := by
    let w : List (Option (Fin 2)) := i.elim [] (fun i => [some i])
    have hw : parabolicOrder w ≤ 1 := by cases i <;> decide +revert
    obtain ⟨F, _, hF, _, hMatch⟩ := hRows I hT₀ hκ hκ₁ hI m j w (hw.trans (by decide)) z.2
    have he := hMatch z.1 hz.1
    have hE' : (fun ω => i.elim ((I.D ϰ ω m).ansatz.linear j z.1 z.2)
        (fun i => covD (yAct S) (I.B z.1) i ((I.D ϰ ω m).ansatz.linear j z.1) z.2))
        =ᵐ[I.P] hI.2.1.cylindricalVectorIntegral (F z.1) := by cases i <;> exact he
    rw [eLpNorm_congr_ae hE']
    have hB (a : Fin (Module.finrank ℝ Y)) : ‖F z.1 a‖ ^ 2 ≤ C * K j ^ 2 := by
      refine (hF z.1 ⟨hz.1.1.le, hz.1.2⟩ a).trans ?_
      have hj : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hp := pow_le_pow_right₀ hj hw
      have hG : 0 ≤ I.T ^ (-deltaLossOf ϰ) := Real.rpow_nonneg hI.2.2.1.1.le _
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg hG (by positivity)) (mul_le_mul_of_nonneg_left
          (hp.trans_eq (pow_one _)) hG) 2) hC.le
    simpa only [M, ENNReal.ofReal_ofNat] using
      hI.2.1.eLpNorm_cylindricalVectorIntegral_le_of_cutoffRows (F z.1) (r := 6)
        (by norm_num) hB
  refine ⟨X', V', hX', hV', ?_, ?_, hE⟩
  · apply memLp_six_prod_of_uniform hX' hM
    filter_upwards [ae_restrict_mem (μ := volume) hD] with z hz
    have he : (fun ω => X' (z, ω)) =ᵐ[I.P] fun ω =>
        ∑ j ∈ A, (I.D ϰ ω m).ansatz.linear j z.1 z.2 := by
      filter_upwards [hE, ae_cutoffDerivative_fullSum_eq I hχ hT₀ hκ hκ₁ hI] with ω hω hS
      exact (hω z hz).1.trans (hS m z.1 hz.1 z.2 k).1
    rw [eLpNorm_congr_ae he]
    have h := (eLpNorm_sum_le (s := A) (μ := I.P) (f := fun j ω =>
      (I.D ϰ ω m).ansatz.linear j z.1 z.2) (by norm_num : (1 : ℝ≥0∞) ≤ 6)).trans
        (Finset.sum_le_sum fun j _ => hNorm z hz j none)
    convert h using 1
    congr 1
    funext ω
    rw [Finset.sum_apply]
  · apply memLp_six_prod_of_uniform hV' hM
    filter_upwards [ae_restrict_mem (μ := volume) hD] with z hz
    have he : (fun ω => V' (z, ω)) =ᵐ[I.P] fun ω => ∑ j ∈ A,
        covD (yAct S) (I.B z.1) k ((I.D ϰ ω m).ansatz.linear j z.1) z.2 := by
      filter_upwards [hE, ae_cutoffDerivative_fullSum_eq I hχ hT₀ hκ hκ₁ hI] with ω hω hS
      exact (hω z hz).2.trans (hS m z.1 hz.1 z.2 k).2
    rw [eLpNorm_congr_ae he]
    have h := (eLpNorm_sum_le (s := A) (μ := I.P) (f := fun j ω =>
      covD (yAct S) (I.B z.1) k ((I.D ϰ ω m).ansatz.linear j z.1) z.2)
        (by norm_num : (1 : ℝ≥0∞) ≤ 6)).trans (Finset.sum_le_sum fun j _ =>
          hNorm z hz j (some k))
    convert h using 1
    congr 1
    funext ω
    rw [Finset.sum_apply]

/-- Internal. Tensoring with a fixed vector commutes with the Bochner integral. -/
theorem integral_tmul_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A : Type*} [MeasurableSpace A]
    (μ : Measure A) (f : A → E) (b : E) :
    (∫ a, f a ∂μ) ⊗ₜ[ℝ] b = ∫ a, f a ⊗ₜ[ℝ] b ∂μ := by
  by_cases h : b = 0
  · simp [h]
  let L := ((TensorProduct.mk ℝ E E).flip b).toContinuousLinearMap
  have hL (v : E) : L v = v ⊗ₜ[ℝ] b := rfl
  have hInject : Function.Injective L := by
    intro x y hxy
    have hz : L (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hnorm := congrArg norm hz
    rw [hL, TensorProduct.norm_tmul, norm_zero, mul_eq_zero] at hnorm
    exact sub_eq_zero.mp (norm_eq_zero.mp (hnorm.resolve_right (norm_ne_zero_iff.mpr h)))
  obtain ⟨_, _, hLip⟩ := L.toLinearMap.injective_iff_antilipschitz.mp hInject
  exact (L.integral_comp_comm' hLip f).symm

/-- Internal. The tensor of a bounded operator applied to a bilinear map has a trilinear bound. -/
theorem tensorTri_bound_and_measurable {A E : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (P : A → E →L[ℝ] E) (hP : StronglyMeasurable P) {D : ℝ}
    (hD : ∀ a, ‖P a‖ ≤ D) (Q : E →ₗ[ℝ] E →ₗ[ℝ] E) :
    let B (a : A) := Q.compr₂ ((TensorProduct.mk ℝ E E).comp (P a).toLinearMap)
    StronglyMeasurable (fun p : A × E × E × E => B p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
    ∃ C : ℝ, ∀ a x y z, ‖B a x y z‖ ≤ C * ‖x‖ * ‖y‖ * ‖z‖ := by
  intro B
  let q := Q.toContinuousBilinearMap
  let g (p : A × E × E × E) := Q p.2.1 p.2.2.1
  have hg : StronglyMeasurable g :=
    q.continuous₂.comp_stronglyMeasurable
      (((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd))).stronglyMeasurable)
  have hK : StronglyMeasurable (fun p : A × E × E × E => P p.1 (g p)) :=
    (continuous_fst.clm_apply continuous_snd : Continuous
      (fun p : (E →L[ℝ] E) × E => p.1 p.2)).comp_stronglyMeasurable
      ((hP.comp_measurable measurable_fst).prodMk hg)
  have hT (p : A × E × E × E) : B p.1 p.2.1 p.2.2.1 p.2.2.2 =
      P p.1 (g p) ⊗ₜ[ℝ] p.2.2.2 := rfl
  refine ⟨?_, ⟨D * ‖q‖, fun a x y z => ?_⟩⟩
  · simp_rw [hT]
    exact (TensorProduct.mk ℝ E E).toContinuousBilinearMap.continuous₂.comp_stronglyMeasurable
      (hK.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd)).stronglyMeasurable)
  · rw [hT (a, x, y, z), TensorProduct.norm_tmul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hd : 0 ≤ D := (norm_nonneg _).trans (hD a)
    calc
      _ ≤ ‖P a‖ * ‖Q x y‖ := (P a).le_opNorm _
      _ ≤ D * (‖q‖ * ‖x‖ * ‖y‖) :=
        mul_le_mul (hD a) (q.le_opNorm₂ x y) (norm_nonneg _) hd
      _ = _ := by ring

/-- Internal. A single outer resonance summand with the two full inner linear fields has
integrable copy sections and its centered scalar tests belong to the third chaos. -/
theorem eventually_cutoffDerivativeWick_duhamel_copies (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω) {ϰ T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → (hI : I.Admissible C₀ ϰ T₀) →
        ∀ (k l : Fin 2) (m i j : ℕ) {t : ℝ}, t ∈ Ioc 0 I.T → ∀ x : Torus2,
          letI : IsProbabilityMeasure I.P := hI.1
          let F (a b c : Ω) :=
            dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ i)
              (fun s y => Q (I.L a m s y) (covD (yAct S) (I.B s) k (I.L b m s) y)) t x ⊗ₜ[ℝ]
                covD (yAct S) (I.B t) l ((I.D ϰ c m).ansatz.linear j t) x
          (∀ᵐ ω ∂I.P, Integrable (fun η => F η η ω) I.P ∧
            Integrable (fun η => F η ω η) I.P ∧ Integrable (fun η => F ω η η) I.P) ∧
          ∀ ℓ : Y₂ →L[ℝ] ℝ, ∃ U : Lp ℝ 2 I.P, U ∈ thirdChaos hI.2.1 ∧
            (fun ω => ℓ (F ω ω ω - (∫ η, F η η ω ∂I.P) -
              (∫ η, F η ω η ∂I.P) - (∫ η, F ω η η ∂I.P))) =ᵐ[I.P] U := by
  classical
  filter_upwards [eventually_exists_cutoffDerivative_jointLinear_memLp_six S hχ,
    eventually_exists_cutoffDerivative_dyadicOperator S hχ] with C₀ hLinear hOp
  obtain ⟨C, _, hOp⟩ := hOp
  intro Ω _ I ϰ T₀ hT₀ hκ hκ₁ hI k l m i j t ht x F
  let : IsProbabilityMeasure I.P := hI.1
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let hW := hI.2.1
  let e := stdOrthonormalBasis ℝ Y
  let D := Ioo 0 t ×ˢ (univ : Set Torus2)
  let μ := (volume : Measure Z).restrict D
  have hD : MeasurableSet D := measurableSet_Ioo.prod MeasurableSet.univ
  let : IsFiniteMeasure μ := by
    have he : μ = (volume.restrict (Ioo 0 t)).prod (volume : Measure Torus2) := by
      dsimp only [μ, D]
      rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
    let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo 0 t)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ofReal_lt_top⟩
    rw [he]
    infer_instance
  obtain ⟨X, V', hXm, hVm, hX₆, hV₆, hXV⟩ := hLinear I hT₀ hκ hκ₁ hI m k
  have hS : D ⊆ Ioc 0 I.T ×ˢ (univ : Set Torus2) :=
    fun _ hz => ⟨⟨hz.1.1, hz.1.2.le.trans ht.2⟩, hz.2⟩
  have hμ : μ ≤ (volume : Measure Z).restrict (Ioc 0 I.T ×ˢ univ) :=
    Measure.restrict_mono hS le_rfl
  obtain ⟨T, hTm, hTb, hT⟩ := hOp I hT₀ hI i ht x
  obtain ⟨J, _, hJ⟩ := exists_ae_cutoffDerivative_sourceRows I hχ hT₀ hκ hκ₁ hI
    m j (some l) (t, x) ht
  let G (ω : Ω) := covD (yAct S) (I.B t) l ((I.D ϰ ω m).ansatz.linear j t) x
  have hG : G =ᵐ[I.P] hW.cylindricalVectorIntegral J := hJ
  let M := ∑ a, ‖J a‖ ^ 2
  have hMg (a : Fin (Module.finrank ℝ Y)) : ‖J a‖ ^ 2 ≤ M :=
    Finset.single_le_sum (fun a _ => sq_nonneg ‖J a‖) (Finset.mem_univ a)
  have hG₆ : MemLp G 6 I.P := by
    apply memLp_iff.2
    rw [eLpNorm_congr_ae hG]
    simpa only [ENNReal.ofReal_ofNat] using
      (hW.eLpNorm_cylindricalVectorIntegral_le_of_cutoffRows J (r := 6)
        (by norm_num) hMg).trans_lt ofReal_lt_top
  let G' := hG₆.aestronglyMeasurable.mk G
  have hg : G =ᵐ[I.P] G' := hG₆.aestronglyMeasurable.ae_eq_mk
  let Z' (p : Z × Ω) := G' p.2
  have hZm : StronglyMeasurable Z' :=
    hG₆.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable measurable_snd
  have hZ₆ : MemLp Z' 6 (μ.prod I.P) := (hG₆.ae_eq hg).comp_snd μ
  obtain ⟨hBm, C', hBb⟩ := tensorTri_bound_and_measurable T hTm hTb Q
  let B (z : Z) := Q.compr₂ ((TensorProduct.mk ℝ Y Y).comp (T z).toLinearMap)
  have hSource : ∀ᵐ z ∂μ, ∃ f g h : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y,
      (∀ a, (fun ω => inner ℝ (e a) (X (z, ω))) =ᵐ[I.P] hW.cylindricalIntegration (f a)) ∧
      (∀ a, (fun ω => inner ℝ (e a) (V' (z, ω))) =ᵐ[I.P] hW.cylindricalIntegration (g a)) ∧
      (∀ a, (fun ω => inner ℝ (e a) (Z' (z, ω))) =ᵐ[I.P] hW.cylindricalIntegration (h a)) := by
    filter_upwards [ae_restrict_mem (μ := volume) hD] with z hz
    have ht' : z.1 ∈ Ioc 0 I.T := ⟨hz.1.1, hz.1.2.le.trans ht.2⟩
    have hz' : z ∈ Ioc 0 I.T ×ˢ (univ : Set Torus2) := ⟨ht', mem_univ _⟩
    choose f hf using fun a : Fin (Module.finrank ℝ Y) =>
      exists_ae_cutoffLinearSum_covD_test I hχ hT₀ hκ hκ₁ hI m ht' z.2 k (innerSL ℝ (e a)) 0
    choose g hg' using fun a : Fin (Module.finrank ℝ Y) =>
      exists_ae_cutoffLinearSum_covD_test I hχ hT₀ hκ hκ₁ hI m ht' z.2 k 0 (innerSL ℝ (e a))
    refine ⟨f, g, fun a => cylindricalVectorTest J (innerSL ℝ (e a)), ?_, ?_, ?_⟩
    · intro a
      have hX : (fun ω => inner ℝ (e a) (X (z, ω))) =ᵐ[I.P]
          fun ω => inner ℝ (e a) (I.L ω m z.1 z.2) :=
        hXV.mono fun ω hw => congrArg (inner ℝ (e a)) (hw z hz').1
      refine hX.trans ?_
      simpa only [zero_apply, add_zero, innerSL_apply_apply] using hf a
    · intro a
      have hV : (fun ω => inner ℝ (e a) (V' (z, ω))) =ᵐ[I.P]
          fun ω => inner ℝ (e a) (covD (yAct S) (I.B z.1) k (I.L ω m z.1) z.2) :=
        hXV.mono fun ω hw => congrArg (inner ℝ (e a)) (hw z hz').2
      refine hV.trans ?_
      simpa only [zero_apply, zero_add, innerSL_apply_apply] using hg' a
    · intro a
      have hZ : (fun ω => inner ℝ (e a) (Z' (z, ω))) =ᵐ[I.P]
          fun ω => inner ℝ (e a) (hW.cylindricalVectorIntegral J ω) :=
        (hg.symm.trans hG).mono fun _ hw => congrArg (inner ℝ (e a)) hw
      exact hZ.trans (hW.ae_apply_cylindricalVectorIntegral J (innerSL ℝ (e a)))
  let F' (a b c : Ω) := ∫ z, B z (X (z, a)) (V' (z, b)) (Z' (z, c)) ∂μ
  have hFW := cutoffWick_integral_trilinear hW e B hBm hBb hXm hVm hZm
    (hX₆.mono_measure (Measure.prod_mono hμ le_rfl))
    (hV₆.mono_measure (Measure.prod_mono hμ le_rfl)) hZ₆ hSource
  let E : Set Ω := {ω | (∀ z ∈ Ioc 0 I.T ×ˢ (univ : Set Torus2),
      X (z, ω) = I.L ω m z.1 z.2 ∧
      V' (z, ω) = covD (yAct S) (I.B z.1) k (I.L ω m z.1) z.2) ∧ G ω = G' ω}
  have hE : ∀ᵐ ω ∂I.P, ω ∈ E := hXV.and hg
  have hF (a b c : Ω) (ha : a ∈ E) (hb : b ∈ E) (hc : c ∈ E) : F a b c = F' a b c := by
    change (∫ z, dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ i) t x z.1 z.2
      (Q (I.L a m z.1 z.2) (covD (yAct S) (I.B z.1) k (I.L b m z.1) z.2)) ∂μ) ⊗ₜ[ℝ]
        G c = F' a b c
    rw [integral_tmul_const]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) hD] with z hz
    have hz' : z ∈ Ioc 0 I.T ×ˢ (univ : Set Torus2) :=
      ⟨⟨hz.1.1, hz.1.2.le.trans ht.2⟩, mem_univ _⟩
    change _ = T z (Q (X (z, a)) (V' (z, b))) ⊗ₜ[ℝ] G' c
    rw [hT z hz, (ha.1 z hz').1, (hb.1 z hz').2, ← hc.2]
  refine ⟨?_, fun ℓ => ?_⟩
  · filter_upwards [hFW.1, hE] with ω hi hw
    exact ⟨hi.1.congr (hE.mono fun η hη => (hF η η ω hη hη hw).symm),
      hi.2.1.congr (hE.mono fun η hη => (hF η ω η hη hw hη).symm),
      hi.2.2.congr (hE.mono fun η hη => (hF ω η η hw hη hη).symm)⟩
  · obtain ⟨U, hU, he⟩ := hFW.2 ℓ
    refine ⟨U, hU, ?_⟩
    filter_upwards [he, hE] with ω hu hw
    change ℓ (F' ω ω ω - (∫ η, F' η η ω ∂I.P) - (∫ η, F' η ω η ∂I.P) -
      (∫ η, F' ω η η ∂I.P)) = U ω at hu
    rw [hF ω ω ω hw hw hw, integral_congr_ae (hE.mono fun η hη => hF η η ω hη hη hw),
      integral_congr_ae (hE.mono fun η hη => hF η ω η hη hw hη),
      integral_congr_ae (hE.mono fun η hη => hF ω η η hw hη hη)]
    exact hu

private theorem cutoffWick_finset_integral {E H Ω ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] [Countable ι]
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E} (hW : IsCylindricalWiener 𝓕 P W)
    (s : Finset ι) (F : ι → Ω → Ω → Ω → H)
    (hF : ∀ i, (∀ᵐ ω ∂P, Integrable (fun η => F i η η ω) P ∧
      Integrable (fun η => F i η ω η) P ∧ Integrable (fun η => F i ω η η) P) ∧
      ∀ ℓ : H →L[ℝ] ℝ, ∃ U : Lp ℝ 2 P, U ∈ thirdChaos hW ∧
        (fun ω => ℓ (F i ω ω ω - (∫ η, F i η η ω ∂P) - (∫ η, F i η ω η ∂P) -
          (∫ η, F i ω η η ∂P))) =ᵐ[P] U) :
    let G (a b c : Ω) := ∑ i ∈ s, F i a b c
    (∀ᵐ ω ∂P, Integrable (fun η => G η η ω) P ∧ Integrable (fun η => G η ω η) P ∧
      Integrable (fun η => G ω η η) P) ∧
    ∀ ℓ : H →L[ℝ] ℝ, ∃ U : Lp ℝ 2 P, U ∈ thirdChaos hW ∧
      (fun ω => ℓ (G ω ω ω - (∫ η, G η η ω ∂P) - (∫ η, G η ω η ∂P) -
        (∫ η, G ω η η ∂P))) =ᵐ[P] U := by
  classical
  intro G
  have hInt := ae_all_iff.2 fun i => (hF i).1
  refine ⟨?_, fun ℓ => ?_⟩
  · filter_upwards [hInt] with ω hω
    exact ⟨integrable_finsetSum s fun i _ => (hω i).1,
      integrable_finsetSum s fun i _ => (hω i).2.1,
      integrable_finsetSum s fun i _ => (hω i).2.2⟩
  · choose U hU he using fun i => (hF i).2 ℓ
    refine ⟨∑ i ∈ s, U i, Submodule.sum_mem _ fun i _ => hU i, ?_⟩
    filter_upwards [hInt, ae_all_iff.2 he, Lp.coeFn_fun_finsetSum s U] with ω hω hE hS
    change ℓ ((∑ i ∈ s, F i ω ω ω) - (∫ η, ∑ i ∈ s, F i η η ω ∂P) -
      (∫ η, ∑ i ∈ s, F i η ω η ∂P) - (∫ η, ∑ i ∈ s, F i ω η η ∂P)) = _
    rw [integral_finsetSum s (fun i _ => (hω i).1),
      integral_finsetSum s (fun i _ => (hω i).2.1),
      integral_finsetSum s (fun i _ => (hω i).2.2), hS, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, map_sum]
    exact Finset.sum_congr rfl fun i _ => hE i

/-- Internal. The actual centered derivative residual has integrable copy sections at every
positive terminal point, and all scalar tests are represented by the closed third chaos. -/
theorem eventually_cutoffDerivativeWick_copies (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω) {ϰ T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → thetaOf ϰ ≤ 1 / 2 →
        (hI : I.Admissible C₀ ϰ T₀) →
        ∀ (k l : Fin 2) (m : ℕ) {t : ℝ}, t ∈ Ioc 0 I.T → ∀ x : Torus2,
          letI : IsProbabilityMeasure I.P := hI.1
          let F (a b c : Ω) := derivativeTriple I ϰ Q k l m a b c t x
          (∀ᵐ ω ∂I.P, Integrable (fun η => F η η ω) I.P ∧
            Integrable (fun η => F η ω η) I.P ∧ Integrable (fun η => F ω η η) I.P) ∧
          ∀ ℓ : Y₂ →L[ℝ] ℝ, ∃ U : Lp ℝ 2 I.P, U ∈ thirdChaos hI.2.1 ∧
            (fun ω => ℓ (F ω ω ω - contraction12 I ϰ Q k l ω m t x -
              contraction13 I ϰ Q k l ω m t x - contraction23 I ϰ Q k l ω m t x))
                =ᵐ[I.P] U := by
  filter_upwards [eventually_cutoffDerivativeWick_duhamel_copies S hχ Q] with C₀ hData
  intro Ω _ I ϰ T₀ hT₀ hκ hκ₁ hθ hI k l m t ht x F
  let : IsProbabilityMeasure I.P := hI.1
  let d := fun j : ℕ => (2 : ℝ) ^ j
  let R := {v : ℕ × ℕ // lowDyadicScale I.T ≤ d v.1 ∧ lowDyadicScale I.T ≤ d v.2 ∧
    ¬ d v.1 ≤ (d v.2) ^ (1 - thetaOf ϰ) ∧ ¬ d v.2 ≤ (d v.1) ^ (1 - thetaOf ϰ)}
  let A := ((Finset.range (2 * (m + 1) + 1)) ×ˢ (Finset.range (m + 2))).preimage
    (Subtype.val : R → ℕ × ℕ) Subtype.val_injective.injOn
  let G (v : R) (a b c : Ω) :=
    dyadicDuhamel (yKernel I.q I.p) χ (d v.1.1)
      (fun s y => Q (I.L a m s y) (covD (yAct S) (I.B s) k (I.L b m s) y)) t x ⊗ₜ[ℝ]
        covD (yAct S) (I.B t) l ((I.D ϰ c m).ansatz.linear v.1.2 t) x
  have hF (a b c : Ω) : F a b c = ∑ v ∈ A, G v a b c :=
    derivativeTriple_eq_finsetSum I ϰ hθ Q k l m a b c t x
  have h := cutoffWick_finset_integral hI.2.1 A G fun v =>
    hData I hT₀ hκ hκ₁ hI k l m v.1.1 v.1.2 ht x
  simpa only [contraction12, contraction13, contraction23, ← hF] using h

/-- Internal. One cubic band with the Duhamel band at index `i`, the outer linear band
at `j`, and the two inner linear bands at `p` and `q`. -/
@[expose] noncomputable def cutoffDerivativeTripleBand (I : Inputs S χ Ω) (ϰ : ℝ)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (m i j p q : ℕ) (a b c : Ω)
    (t : ℝ) (x : Torus2) : Y₂ :=
  dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ i)
    (fun s y => Q ((I.D ϰ a m).ansatz.linear p s y)
      (covD (yAct S) (I.B s) k ((I.D ϰ b m).ansatz.linear q s) y)) t x ⊗ₜ[ℝ]
    covD (yAct S) (I.B t) l ((I.D ϰ c m).ansatz.linear j t) x

/-- Internal. Subtract the three repeated-input expectations of one cubic band. -/
@[expose] noncomputable def cutoffDerivativeWickBand (I : Inputs S χ Ω) (ϰ : ℝ)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (m i j p q : ℕ) (ω : Ω)
    (t : ℝ) (x : Torus2) : Y₂ :=
  let F (a b c : Ω) := cutoffDerivativeTripleBand I ϰ Q k l m i j p q a b c t x
  F ω ω ω - (∫ η, F η η ω ∂I.P) - (∫ η, F η ω η ∂I.P) - (∫ η, F ω η η ∂I.P)

/-- Internal. A linear band and its covariant derivative have matching joint versions. -/
theorem exists_joint_cutoffDerivativeLinearBand (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128) (hκ : 0 < kappaOf ϰ)
    (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀) (m j : ℕ) (k : Fin 2) :
    ∃ X D : Z × Ω → Y, StronglyMeasurable X ∧ StronglyMeasurable D ∧
      ∀ᵐ ω ∂I.P, ∀ z : Z, z.1 ∈ Ioc 0 I.T →
        X (z, ω) = (I.D ϰ ω m).ansatz.linear j z.1 z.2 ∧
        D (z, ω) = covD (yAct S) (I.B z.1) k ((I.D ϰ ω m).ansatz.linear j z.1) z.2 := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let A := Ioc (0 : ℝ) I.T ×ˢ (univ : Set Cover)
  let E := {p : Z × Ω | p.1.1 ∈ Ioc 0 I.T}
  have hE : MeasurableSet E := (measurable_fst.comp measurable_fst) measurableSet_Ioc
  let r (x : Torus2) (i : Fin 2) :=
    ((AddCircle.measurableEquivIoc (2 * Real.pi) (0 : ℝ) (x i)).1 : ℝ)
  have hr : Measurable r := Measurable.of_eval fun i =>
    measurable_subtype_coe.comp ((AddCircle.measurableEquivIoc (2 * Real.pi) 0).measurable.comp
      (measurable_pi_apply i))
  have hπ (x : Torus2) : torusProj (r x) = x := by
    funext i
    exact AddCircle.coe_equivIoc (p := 2 * Real.pi) (a := 0)
  let lift (p : E) : A := ⟨(p.1.1.1, r p.1.1.2), p.2, mem_univ _⟩
  have hl : Measurable lift := (((measurable_fst.comp measurable_fst).prodMk
    (hr.comp (measurable_snd.comp measurable_fst))).comp measurable_subtype_coe).subtype_mk
  let J (p : E) : Ω × A := (p.1.2, lift p)
  have hJ : Measurable J := (measurable_snd.comp measurable_subtype_coe).prodMk hl
  obtain ⟨X, hX, heX⟩ := exists_joint_cutoffLinearJet I hχ hT₀ hκ₁ hI m j 0 Fin.elim0
  obtain ⟨D, hD, heD⟩ := exists_joint_cutoffLinearJet I hχ hT₀ hκ₁ hI m j 1
    (fun _ => (0, Pi.single k 1))
  let X' (p : Z × Ω) : Y := if hp : p ∈ E then X (J ⟨p, hp⟩) else 0
  let B (ξ : A) : 𝔤 := I.B ξ.1.1 (torusProj ξ.1.2) k
  have hB : Continuous B := (PiLp.continuous_apply 2 _ k).comp
    (continuousOn_iff_continuous_domRestrict.1 hI.2.2.2.2.1.1.2.1.1.continuousOn)
  let V (p : E) : Y := D (J p) + yAct S (B (lift p)) (X (J p))
  have hV : StronglyMeasurable V := (hD.comp_measurable hJ).add
    ((yAct S).toContinuousBilinearMap.continuous₂.comp_stronglyMeasurable
      ((hB.stronglyMeasurable.comp_measurable hl).prodMk (hX.comp_measurable hJ)))
  let V' (p : Z × Ω) : Y := if hp : p ∈ E then V ⟨p, hp⟩ else 0
  refine ⟨X', V', ((hX.measurable.comp hJ).dite
    (g := fun _ => 0) measurable_const hE).stronglyMeasurable,
    (hV.measurable.dite (g := fun _ => 0) measurable_const hE).stronglyMeasurable, ?_⟩
  obtain ⟨_, _, hSmooth⟩ := ae_cutoffLinearRealizations I hχ hT₀ hκ hκ₁ hI
  filter_upwards [heX, heD, hSmooth] with ω hx hv hω z hz
  have hp : (z, ω) ∈ E := hz
  have hX' : X (J ⟨(z, ω), hp⟩) = (I.D ϰ ω m).ansatz.linear j z.1 z.2 := by
    rw [show J ⟨(z, ω), hp⟩ = (ω, lift ⟨(z, ω), hp⟩) from rfl, hx, cutoffLinearJet,
      iteratedFDerivWithin_zero_apply]
    exact congrArg ((I.D ϰ ω m).ansatz.linear j z.1) (hπ _)
  refine ⟨(dite_eq_left hp).trans hX', (dite_eq_left hp).trans ?_⟩
  let ξ := r z.2
  let f (u : Cover) := (I.D ϰ ω m).ansatz.linear j z.1 (torusProj u)
  let g (p : ℝ × Cover) := (I.D ϰ ω m).ansatz.linear j p.1 (torusProj p.2)
  have hder := ((hω m j).1.differentiableOn (by simp) (z.1, ξ)
    (show (z.1, ξ) ∈ A from ⟨hz, mem_univ _⟩)).hasFDerivWithinAt
  have h := hder.comp_hasFDerivAt ξ ((hasFDerivAt_const z.1 ξ).prodMk (hasFDerivAt_id ξ))
    (Eventually.of_forall fun y => (show (z.1, y) ∈ A from ⟨hz, mem_univ _⟩))
  have hd : fderiv ℝ f ξ (Pi.single k 1) =
      fderivWithin ℝ g A (z.1, ξ) (0, Pi.single k 1) := by
    have he := h.fderiv
    change fderiv ℝ f ξ = _ at he
    exact congrArg (fun L : Cover →L[ℝ] Y => L (Pi.single k 1)) he
  have hv' : D (J ⟨(z, ω), hp⟩) = fderivWithin ℝ g A (z.1, ξ) (0, Pi.single k 1) := by
    have hU : UniqueDiffOn ℝ A := (uniqueDiffOn_Ioc _ _).prod uniqueDiffOn_univ
    rw [show J ⟨(z, ω), hp⟩ = (ω, lift ⟨(z, ω), hp⟩) from rfl, hv, cutoffLinearJet,
      iteratedFDerivWithin_one_apply (hU _ (lift ⟨(z, ω), hp⟩).2)]
  change D (J ⟨(z, ω), hp⟩) + yAct S (I.B z.1 (torusProj ξ) k) (X (J ⟨(z, ω), hp⟩)) = _
  rw [hv', hX', ← hd, hπ, covD, ← hπ z.2, torusPartial_torusProj h.differentiableAt, hπ]
  rfl

private theorem exists_joint_cutoffDerivativeTripleBand (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128) (hκ : 0 < kappaOf ϰ)
    (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (k l : Fin 2) (m i j p q : ℕ) :
    ∃ G : Z × (Ω × Ω × Ω) → Y₂, StronglyMeasurable G ∧
      ∃ E : Set Ω, (∀ᵐ ω ∂I.P, ω ∈ E) ∧
        ∀ a ∈ E, ∀ b ∈ E, ∀ c ∈ E, ∀ z : Z, z.1 ∈ Ioc 0 I.T →
          G (z, a, b, c) = cutoffDerivativeTripleBand I ϰ Q k l m i j p q a b c z.1 z.2 := by
  classical
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨X, _, hX, _, hXe⟩ := exists_joint_cutoffDerivativeLinearBand I hχ hT₀ hκ hκ₁ hI m p k
  obtain ⟨_, V, _, hV, hVe⟩ := exists_joint_cutoffDerivativeLinearBand I hχ hT₀ hκ hκ₁ hI m q k
  obtain ⟨_, L, _, hL, hLe⟩ := exists_joint_cutoffDerivativeLinearBand I hχ hT₀ hκ hκ₁ hI m j l
  let U := Z × (Ω × Ω × Ω)
  let A := cutoffDerivativeSourceKernel I (i + 3) i none
  let F (u : U) (v : Z) := A u.1 v (Q (X (v, u.2.1)) (V (v, u.2.2.1)))
  let D (u : U) := ∫ v, F u v ∂(volume : Measure Z)
  have hA : StronglyMeasurable (fun s : U × Z => A s.1.1 s.2) :=
    (stronglyMeasurable_cutoffDerivativeSourceKernel I hχ hI (i + 3) i none).comp_measurable
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hQm : StronglyMeasurable (fun s : U × Z => Q (X (s.2, s.1.2.1)) (V (s.2, s.1.2.2.1))) :=
    Q.toContinuousBilinearMap.continuous₂.comp_stronglyMeasurable
      ((hX.comp_measurable (measurable_snd.prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_fst)))).prodMk
      (hV.comp_measurable (measurable_snd.prodMk
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))))
  have hF : StronglyMeasurable (fun s : U × Z => F s.1 s.2) :=
    (continuous_fst.clm_apply continuous_snd : Continuous (fun p : (Y →L[ℝ] Y) × Y =>
      p.1 p.2)).comp_stronglyMeasurable (hA.prodMk hQm)
  let G (u : U) := D u ⊗ₜ[ℝ] L (u.1, u.2.2.2)
  have hG : StronglyMeasurable G :=
    (TensorProduct.mk ℝ Y Y).toContinuousBilinearMap.continuous₂.comp_stronglyMeasurable
      (hF.integral_prod_right.prodMk (hL.comp_measurable
        (measurable_fst.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  let E : Set Ω := {ω | (∀ z : Z, z.1 ∈ Ioc 0 I.T →
      X (z, ω) = (I.D ϰ ω m).ansatz.linear p z.1 z.2) ∧
      (∀ z : Z, z.1 ∈ Ioc 0 I.T →
        V (z, ω) = covD (yAct S) (I.B z.1) k ((I.D ϰ ω m).ansatz.linear q z.1) z.2) ∧
      (∀ z : Z, z.1 ∈ Ioc 0 I.T →
        L (z, ω) = covD (yAct S) (I.B z.1) l ((I.D ϰ ω m).ansatz.linear j z.1) z.2)}
  refine ⟨G, hG, E, ?_, ?_⟩
  · filter_upwards [hXe, hVe, hLe] with ω hx hv hl
    exact ⟨fun z hz => (hx z hz).1, fun z hz => (hv z hz).2, fun z hz => (hl z hz).2⟩
  · intro a ha b hb c hc z hz
    let s := Ioo 0 z.1 ×ˢ (univ : Set Torus2)
    have hs : MeasurableSet s := measurableSet_Ioo.prod MeasurableSet.univ
    let f (v : Z) := dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ i) z.1 z.2 v.1 v.2
      (Q ((I.D ϰ a m).ansatz.linear p v.1 v.2)
        (covD (yAct S) (I.B v.1) k ((I.D ϰ b m).ansatz.linear q v.1) v.2))
    have hf : F (z, a, b, c) = s.indicator f := by
      funext v
      by_cases hv : v ∈ s
      · have hv' : (z, v) ∈ {w : Z × Z | 0 < w.2.1 ∧ w.2.1 < w.1.1 ∧ w.1.1 ≤ I.T} :=
          ⟨hv.1.1, hv.1.2, hz.2⟩
        have hvT : v.1 ∈ Ioc 0 I.T := ⟨hv.1.1, hv.1.2.le.trans hz.2⟩
        simp only [F, A, cutoffDerivativeSourceKernel, indicator_of_mem hv',
          Option.elim_none, indicator_of_mem hv]
        rw [cutoffDerivativeWordKernel_empty_eq_dyadic I hχ hI.2.2.2.1 le_rfl,
          ha.1 v hvT, hb.2.1 v hvT]
      · have hv' : (z, v) ∉ {w : Z × Z | 0 < w.2.1 ∧ w.2.1 < w.1.1 ∧ w.1.1 ≤ I.T} :=
          fun h => hv ⟨⟨h.1, h.2.1⟩, mem_univ _⟩
        simp only [F, A, cutoffDerivativeSourceKernel, indicator_of_notMem hv',
          zero_apply, indicator_of_notMem hv]
    change D (z, a, b, c) ⊗ₜ[ℝ] L (z, c) = _
    rw [hc.2.2 z hz, show D (z, a, b, c) = ∫ v in s, f v by
      rw [show D (z, a, b, c) = ∫ v, F (z, a, b, c) v from rfl, hf, integral_indicator hs]]
    rfl

/-- Internal. A cubic band and its three copy integrals have a joint version agreeing
with the actual centered band at all positive terminal points on a full-measure event. -/
theorem exists_joint_cutoffDerivativeWickBand (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128) (hκ : 0 < kappaOf ϰ)
    (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (k l : Fin 2) (m i j p q : ℕ) :
    ∃ G : Z × Ω → Y₂, StronglyMeasurable G ∧
      ∀ᵐ ω ∂I.P, ∀ z : Z, z.1 ∈ Ioc 0 I.T →
        G (z, ω) = cutoffDerivativeWickBand I ϰ Q k l m i j p q ω z.1 z.2 := by
  obtain ⟨F, hF, E, hE, hEq⟩ :=
    exists_joint_cutoffDerivativeTripleBand I hχ hT₀ hκ hκ₁ hI Q k l m i j p q
  let F₀ (z : Z × Ω) := F (z.1, z.2, z.2, z.2)
  let F₁ (z : Z × Ω) (η : Ω) := F (z.1, η, η, z.2)
  let F₂ (z : Z × Ω) (η : Ω) := F (z.1, η, z.2, η)
  let F₃ (z : Z × Ω) (η : Ω) := F (z.1, z.2, η, η)
  have hm : Measurable (fun u : (Z × Ω) × Ω => u.1.1) := measurable_fst.comp measurable_fst
  have hw : Measurable (fun u : (Z × Ω) × Ω => u.1.2) := measurable_snd.comp measurable_fst
  have h₀ : StronglyMeasurable F₀ := hF.comp_measurable
    (measurable_fst.prodMk (measurable_snd.prodMk (measurable_snd.prodMk measurable_snd)))
  have h₁ : StronglyMeasurable (fun u : (Z × Ω) × Ω => F₁ u.1 u.2) := hF.comp_measurable
    (hm.prodMk (measurable_snd.prodMk (measurable_snd.prodMk hw)))
  have h₂ : StronglyMeasurable (fun u : (Z × Ω) × Ω => F₂ u.1 u.2) := hF.comp_measurable
    (hm.prodMk (measurable_snd.prodMk (hw.prodMk measurable_snd)))
  have h₃ : StronglyMeasurable (fun u : (Z × Ω) × Ω => F₃ u.1 u.2) := hF.comp_measurable
    (hm.prodMk (hw.prodMk (measurable_snd.prodMk measurable_snd)))
  let : IsProbabilityMeasure I.P := hI.1
  refine ⟨fun z => F₀ z - (∫ η, F₁ z η ∂I.P) - (∫ η, F₂ z η ∂I.P) -
    (∫ η, F₃ z η ∂I.P),
    ((h₀.sub h₁.integral_prod_right).sub h₂.integral_prod_right).sub h₃.integral_prod_right, ?_⟩
  filter_upwards [hE] with ω hω z hz
  have he₁ : (∫ η, F₁ (z, ω) η ∂I.P) = ∫ η,
      cutoffDerivativeTripleBand I ϰ Q k l m i j p q η η ω z.1 z.2 ∂I.P :=
    integral_congr_ae (hE.mono fun η hη => hEq η hη η hη ω hω z hz)
  have he₂ : (∫ η, F₂ (z, ω) η ∂I.P) = ∫ η,
      cutoffDerivativeTripleBand I ϰ Q k l m i j p q η ω η z.1 z.2 ∂I.P :=
    integral_congr_ae (hE.mono fun η hη => hEq η hη ω hω η hη z hz)
  have he₃ : (∫ η, F₃ (z, ω) η ∂I.P) = ∫ η,
      cutoffDerivativeTripleBand I ϰ Q k l m i j p q ω η η z.1 z.2 ∂I.P :=
    integral_congr_ae (hE.mono fun η hη => hEq ω hω η hη η hη z hz)
  change F (z, ω, ω, ω) - _ - _ - _ = _
  rw [hEq ω hω ω hω ω hω z hz, he₁, he₂, he₃]
  rfl
/-- Internal. Each value or first derivative band has a uniform sixth moment on the slab. -/
theorem eventually_cutoffDerivative_bandPoint_six (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ C > (0 : ℝ),
      ∀ {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω) {ϰ T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → I.Admissible C₀ ϰ T₀ →
        ∀ (m b : ℕ) (z : Z), z.1 ∈ Ioc 0 I.T → ∀ w : Option (Fin 2),
          eLpNorm (fun ω => w.elim ((I.D ϰ ω m).ansatz.linear b z.1 z.2)
            (fun k => covD (yAct S) (I.B z.1) k ((I.D ϰ ω m).ansatz.linear b z.1) z.2))
            6 I.P ≤ ofReal (Real.sqrt ((6 + 2) * (Module.finrank ℝ Y : ℝ) *
              (C * (I.T ^ (-deltaLossOf ϰ) * ((2 : ℝ) ^ b)) ^ 2))) := by
  filter_upwards [eventually_exists_cutoffLinearWord_rows_bound S hχ] with C₀ hData
  obtain ⟨C, hC, hRows⟩ := hData
  refine ⟨C, hC, ?_⟩
  intro Ω _ I ϰ T₀ hT₀ hκ hκ₁ hI m b z hz w
  let : IsProbabilityMeasure I.P := hI.1
  let d := Module.finrank ℝ Y
  let J (b : ℕ) := I.T ^ (-deltaLossOf ϰ) * ((2 : ℝ) ^ b)
  let v : List (Option (Fin 2)) := w.elim [] (fun k => [some k])
  have hv : parabolicOrder v ≤ 1 := by cases w <;> decide +revert
  obtain ⟨S', _, hS, _, he⟩ := hRows I hT₀ hκ hκ₁ hI m b v (hv.trans (by decide)) z.2
  have hE : (fun ω => w.elim ((I.D ϰ ω m).ansatz.linear b z.1 z.2)
      (fun k => covD (yAct S) (I.B z.1) k ((I.D ϰ ω m).ansatz.linear b z.1) z.2))
      =ᵐ[I.P] hI.2.1.cylindricalVectorIntegral (S' z.1) := by
    cases w <;> exact he z.1 hz
  rw [eLpNorm_congr_ae hE]
  have hB (a : Fin d) : ‖S' z.1 a‖ ^ 2 ≤ C * J b ^ 2 := by
    refine (hS z.1 ⟨hz.1.le, hz.2⟩ a).trans ?_
    have hb : 1 ≤ (2 : ℝ) ^ b := one_le_pow₀ (by norm_num)
    have hG : 0 ≤ I.T ^ (-deltaLossOf ϰ) := Real.rpow_nonneg hI.2.2.1.1.le _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hG (by positivity))
      (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hb hv).trans_eq (pow_one _)) hG) 2)
      hC.le
  simpa only [J, d, ENNReal.ofReal_ofNat] using
    hI.2.1.eLpNorm_cylindricalVectorIntegral_le_of_cutoffRows (S' z.1) (r := 6)
      (by norm_num) hB


/-- Internal. A scalar source section is the finite Wick expansion of the three
actual adjoint-column kernels. -/
@[expose] def cutoffDerivativeBandSectionRows (I : Inputs S χ Ω)
    [IsProbabilityMeasure I.P] (hW : IsCylindricalWiener I.filtration I.P I.W)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (m i j p q : ℕ) (ℓ : Y₂ →L[ℝ] ℝ)
    (t z : Z) (X : Ω → ℝ) : Prop :=
  let e := stdOrthonormalBasis ℝ Y
  let A := dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ i)
  ∃ f g h : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y,
    (∀ a, (f a : Lp Y 2 (volume : Measure Z)) =ᵐ[volume] fun v =>
      (cutoffDerivativeSourceKernel I m p none z v).adjoint (e a)) ∧
    (∀ a, (g a : Lp Y 2 (volume : Measure Z)) =ᵐ[volume] fun v =>
      (cutoffDerivativeSourceKernel I m q (some k) z v).adjoint (e a)) ∧
    (∀ a, (h a : Lp Y 2 (volume : Measure Z)) =ᵐ[volume] fun v =>
      (cutoffDerivativeSourceKernel I m j (some l) t v).adjoint (e a)) ∧
    X =ᵐ[I.P] (∑ a : Fin (Module.finrank ℝ Y) × Fin (Module.finrank ℝ Y) ×
        Fin (Module.finrank ℝ Y),
      ℓ (A t.1 t.2 z.1 z.2 (Q (e a.1) (e a.2.1)) ⊗ₜ[ℝ] e a.2.2) •
        wickCubicLp hW (f a.1) (g a.2.1) (h a.2.2) : Lp ℝ 2 I.P)

/-- Internal. The actual triple agrees with the source integral of matching pathwise sections. -/
theorem cutoffDerivativeTripleBand_eq_integral_of_sections
    (I : Inputs S χ Ω) (ϰ : ℝ) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (k l : Fin 2) (m i j p q : ℕ) (a b c : Ω) (t : ℝ) (x : Torus2)
    (X V : Z → Y) (L : Y) (A : Z → Y →L[ℝ] Y)
    (hA : ∀ z ∈ Ioo 0 t ×ˢ (univ : Set Torus2),
      A z = dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ i) t x z.1 z.2)
    (hX : ∀ z ∈ Ioo 0 t ×ˢ (univ : Set Torus2),
      X z = (I.D ϰ a m).ansatz.linear p z.1 z.2)
    (hV : ∀ z ∈ Ioo 0 t ×ˢ (univ : Set Torus2),
      V z = covD (yAct S) (I.B z.1) k ((I.D ϰ b m).ansatz.linear q z.1) z.2)
    (hL : L = covD (yAct S) (I.B t) l ((I.D ϰ c m).ansatz.linear j t) x) :
    cutoffDerivativeTripleBand I ϰ Q k l m i j p q a b c t x =
      ∫ z in Ioo 0 t ×ˢ (univ : Set Torus2), A z (Q (X z) (V z)) ⊗ₜ[ℝ] L := by
  unfold cutoffDerivativeTripleBand dyadicDuhamel
  rw [integral_tmul_const]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo.prod MeasurableSet.univ)]
    with z hz
  rw [hA z hz, hX z hz, hV z hz, hL]

private theorem exists_cutoffDerivative_testRows (I : Inputs S χ Ω)
    {C₀ ϰ T₀ : ℝ} (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀)
    (m j : ℕ) (w : Option (Fin 2)) (z : Z) (hz : z.1 ∈ Ioc 0 I.T)
    {X : Ω → Y} (hX : X =ᵐ[I.P] fun ω => w.elim ((I.D ϰ ω m).ansatz.linear j z.1 z.2)
      (fun k => covD (yAct S) (I.B z.1) k ((I.D ϰ ω m).ansatz.linear j z.1) z.2)) :
    letI : IsProbabilityMeasure I.P := hI.1
    let e := stdOrthonormalBasis ℝ Y
    ∃ f : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y,
      (∀ a, (f a : Lp Y 2 (volume : Measure Z)) =ᵐ[volume] fun v =>
        (cutoffDerivativeSourceKernel I m j w z v).adjoint (e a)) ∧
      ∀ a, (fun ω => inner ℝ (e a) (X ω)) =ᵐ[I.P] hI.2.1.cylindricalIntegration (f a) := by
  let : IsProbabilityMeasure I.P := hI.1
  obtain ⟨f, hf, he⟩ := exists_ae_cutoffDerivative_sourceRows I hχ hT₀ hκ hκ₁ hI m j w z hz
  refine ⟨f, hf, fun a => ?_⟩
  filter_upwards [hX.trans he] with ω hω
  rw [hω, hI.2.1.inner_basis_cylindricalVectorIntegral f a]

private theorem cutoffWick_copy_congr {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {P : Measure Ω}
    {F G : Ω → Ω → Ω → H} {E : Set Ω} (hE : ∀ᵐ ω ∂P, ω ∈ E)
    (h : ∀ a ∈ E, ∀ b ∈ E, ∀ c ∈ E, F a b c = G a b c) :
    ((∀ᵐ ω ∂P, Integrable (fun η => G η η ω) P ∧ Integrable (fun η => G η ω η) P ∧
        Integrable (fun η => G ω η η) P) →
      ∀ᵐ ω ∂P, Integrable (fun η => F η η ω) P ∧ Integrable (fun η => F η ω η) P ∧
        Integrable (fun η => F ω η η) P) ∧
    (fun ω => F ω ω ω - (∫ η, F η η ω ∂P) - (∫ η, F η ω η ∂P) -
      (∫ η, F ω η η ∂P)) =ᵐ[P]
        fun ω => G ω ω ω - (∫ η, G η η ω ∂P) - (∫ η, G η ω η ∂P) -
          (∫ η, G ω η η ∂P) := by
  constructor
  · intro hi
    filter_upwards [hE, hi] with ω hw hω
    exact ⟨hω.1.congr (hE.mono fun η hη => (h η hη η hη ω hw).symm),
      hω.2.1.congr (hE.mono fun η hη => (h η hη ω hw η hη).symm),
      hω.2.2.congr (hE.mono fun η hη => (h ω hw η hη η hη).symm)⟩
  · filter_upwards [hE] with ω hw
    rw [h ω hw ω hw ω hw, integral_congr_ae (hE.mono fun η hη => h η hη η hη ω hw),
      integral_congr_ae (hE.mono fun η hη => h η hη ω hw η hη),
      integral_congr_ae (hE.mono fun η hη => h ω hw η hη η hη)]

private def cutoffDerivativeBandJointRows (I : Inputs S χ Ω)
    {C₀ ϰ T₀ : ℝ} (hI : I.Admissible C₀ ϰ T₀) (k l : Fin 2) (m j p q : ℕ)
    (t z : Z) (X V : Z × Ω → Y) (L : Ω → Y) : Prop :=
    letI : IsProbabilityMeasure I.P := hI.1
    let e := stdOrthonormalBasis ℝ Y
    ∃ f g h : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y,
      (∀ a, (f a : Lp Y 2 (volume : Measure Z)) =ᵐ[volume] fun v =>
        (cutoffDerivativeSourceKernel I m p none z v).adjoint (e a)) ∧
      (∀ a, (g a : Lp Y 2 (volume : Measure Z)) =ᵐ[volume] fun v =>
        (cutoffDerivativeSourceKernel I m q (some k) z v).adjoint (e a)) ∧
      (∀ a, (h a : Lp Y 2 (volume : Measure Z)) =ᵐ[volume] fun v =>
        (cutoffDerivativeSourceKernel I m j (some l) t v).adjoint (e a)) ∧
      (∀ a, (fun ω => inner ℝ (e a) (X (z, ω))) =ᵐ[I.P] hI.2.1.cylindricalIntegration (f a)) ∧
      (∀ a, (fun ω => inner ℝ (e a) (V (z, ω))) =ᵐ[I.P] hI.2.1.cylindricalIntegration (g a)) ∧
      (∀ a, (fun ω => inner ℝ (e a) (L ω)) =ᵐ[I.P] hI.2.1.cylindricalIntegration (h a))

private theorem cutoffDerivative_bandSections_of_rows (I : Inputs S χ Ω)
    {C₀ ϰ T₀ : ℝ} (hI : I.Admissible C₀ ϰ T₀)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (m i j p q : ℕ) {t : ℝ}
    (ht : t ∈ Ioc 0 I.T) (x : Torus2) :
    letI : IsProbabilityMeasure I.P := hI.1
    let D := Ioo 0 t ×ˢ (univ : Set Torus2)
    let μ := (volume : Measure Z).restrict D
    ∀ [IsFiniteMeasure μ] (X V : Z × Ω → Y) (L : Ω → Y),
      StronglyMeasurable X → StronglyMeasurable V → StronglyMeasurable L →
      MemLp X 6 (μ.prod I.P) → MemLp V 6 (μ.prod I.P) → MemLp L 6 I.P →
      (∀ᵐ ω ∂I.P, ∀ z : Z, z.1 ∈ Ioc 0 I.T →
        X (z, ω) = (I.D ϰ ω m).ansatz.linear p z.1 z.2) →
      (∀ᵐ ω ∂I.P, ∀ z : Z, z.1 ∈ Ioc 0 I.T →
        V (z, ω) = covD (yAct S) (I.B z.1) k ((I.D ϰ ω m).ansatz.linear q z.1) z.2) →
      (L =ᵐ[I.P] fun ω => covD (yAct S) (I.B t) l ((I.D ϰ ω m).ansatz.linear j t) x) →
      ∀ (T : Z → Y →L[ℝ] Y), StronglyMeasurable T → ∀ (K : ℝ), (∀ z, ‖T z‖ ≤ K) →
      (∀ z ∈ D, T z = dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ i) t x z.1 z.2) →
      (∀ᵐ z ∂μ, cutoffDerivativeBandJointRows I hI k l m j p q (t, x) z X V L) →
      let F (a b c : Ω) := cutoffDerivativeTripleBand I ϰ Q k l m i j p q a b c t x
      (∀ᵐ ω ∂I.P, Integrable (fun η => F η η ω) I.P ∧
        Integrable (fun η => F η ω η) I.P ∧ Integrable (fun η => F ω η η) I.P) ∧
      ∀ ℓ : Y₂ →L[ℝ] ℝ, ∃ (X : Z × Ω → ℝ) (U : Lp ℝ 2 I.P),
        Measurable X ∧ MemLp X 2 (μ.prod I.P) ∧ U ∈ thirdChaos hI.2.1 ∧
        ((fun ω => ∫ z, X (z, ω) ∂μ) =ᵐ[I.P] U) ∧
        ((fun ω => ℓ (cutoffDerivativeWickBand I ϰ Q k l m i j p q ω t x)) =ᵐ[I.P] U) ∧
        ∀ᵐ z ∂μ, cutoffDerivativeBandSectionRows I hI.2.1 Q k l m i j p q ℓ (t, x) z
          (fun ω => X (z, ω)) := by
  classical
  intro D μ _ X V L hXm hVm hLm hX₆ hV₆ hL₆ hXe hVe hLe' T hTm K hTb hT hS F
  let : IsProbabilityMeasure I.P := hI.1
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let e := stdOrthonormalBasis ℝ Y
  have hD : MeasurableSet D := measurableSet_Ioo.prod MeasurableSet.univ
  have hPos : ∀ z ∈ D, z.1 ∈ Ioc 0 I.T :=
    fun _ hz => ⟨hz.1.1, hz.1.2.le.trans ht.2⟩
  let Z' (u : Z × Ω) := L u.2
  have hZm : StronglyMeasurable Z' := hLm.comp_measurable measurable_snd
  have hZ₆ : MemLp Z' 6 (μ.prod I.P) := hL₆.comp_snd μ
  let B (z : Z) := Q.compr₂ ((TensorProduct.mk ℝ Y Y).comp (T z).toLinearMap)
  obtain ⟨hBm, C', hBb⟩ := tensorTri_bound_and_measurable T hTm hTb Q
  have hSrc : ∀ᵐ z ∂μ, ∃ f g h : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y,
      (∀ a, (fun ω => inner ℝ (e a) (X (z, ω))) =ᵐ[I.P] hI.2.1.cylindricalIntegration (f a)) ∧
      (∀ a, (fun ω => inner ℝ (e a) (V (z, ω))) =ᵐ[I.P] hI.2.1.cylindricalIntegration (g a)) ∧
      (∀ a, (fun ω => inner ℝ (e a) (Z' (z, ω))) =ᵐ[I.P] hI.2.1.cylindricalIntegration (h a)) :=
    hS.mono fun _ ⟨f, g, h, _, _, _, hf, hg, hh⟩ => ⟨f, g, h, hf, hg, hh⟩
  obtain ⟨hRI, hRS⟩ := cutoffWick_integral_trilinear_sections (μ := μ) (X := X)
    («Y» := V) («Z» := Z')
    hI.2.1 e B hBm hBb hXm hVm hZm hX₆ hV₆ hZ₆ hSrc
  let E : Set Ω := {ω | (∀ z : Z, z.1 ∈ Ioc 0 I.T →
      X (z, ω) = (I.D ϰ ω m).ansatz.linear p z.1 z.2) ∧
    (∀ z : Z, z.1 ∈ Ioc 0 I.T →
      V (z, ω) = covD (yAct S) (I.B z.1) k ((I.D ϰ ω m).ansatz.linear q z.1) z.2) ∧
    L ω = covD (yAct S) (I.B t) l ((I.D ϰ ω m).ansatz.linear j t) x}
  have hE : ∀ᵐ ω ∂I.P, ω ∈ E := by
    filter_upwards [hXe, hVe, hLe'] with ω hx hv hl
    exact ⟨hx, hv, hl⟩
  let F' (a b c : Ω) := ∫ z, B z (X (z, a)) (V (z, b)) (Z' (z, c)) ∂μ
  have hF (a b c : Ω) (ha : a ∈ E) (hb : b ∈ E) (hc : c ∈ E) : F a b c = F' a b c :=
    cutoffDerivativeTripleBand_eq_integral_of_sections I ϰ Q k l m i j p q a b c t x
      (fun z => X (z, a)) (fun z => V (z, b)) (L c) T hT
      (fun z hz => ha.1 z (hPos z hz)) (fun z hz => hb.2.1 z (hPos z hz)) hc.2.2
  obtain ⟨hInt, hEq⟩ := cutoffWick_copy_congr hE (fun a ha b hb c hc => hF a b c ha hb hc)
  refine ⟨hInt hRI, fun ℓ => ?_⟩
  specialize hRS ℓ
  rcases hRS with ⟨R, U, hRm, hR₂, hUC, hU, hRe, hRow⟩
  refine ⟨R, U, hRm, hR₂, hUC, hU, Filter.EventuallyEq.trans (hEq.fun_comp ℓ) hRe, ?_⟩
  filter_upwards [hRow, hS, ae_restrict_mem (μ := volume) hD] with z hr hsz hz
  obtain ⟨f, g, h, hf, hg, hh, h₁, h₂, h₃⟩ := hsz
  refine ⟨f, g, h, hf, hg, hh, ?_⟩
  simpa only [B, LinearMap.compr₂_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, TensorProduct.mk_apply, hT z hz] using hr f g h h₁ h₂ h₃

private theorem cutoffDerivative_bandSections_of_joint (I : Inputs S χ Ω)
    {C₀ ϰ T₀ : ℝ} (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (m i j p q : ℕ) {t : ℝ}
    (ht : t ∈ Ioc 0 I.T) (x : Torus2) :
    letI : IsProbabilityMeasure I.P := hI.1
    let D := Ioo 0 t ×ˢ (univ : Set Torus2)
    let μ := (volume : Measure Z).restrict D
    ∀ [IsFiniteMeasure μ] (X V : Z × Ω → Y) (L : Ω → Y),
      StronglyMeasurable X → StronglyMeasurable V → StronglyMeasurable L →
      MemLp X 6 (μ.prod I.P) → MemLp V 6 (μ.prod I.P) → MemLp L 6 I.P →
      (∀ᵐ ω ∂I.P, ∀ z : Z, z.1 ∈ Ioc 0 I.T →
        X (z, ω) = (I.D ϰ ω m).ansatz.linear p z.1 z.2) →
      (∀ᵐ ω ∂I.P, ∀ z : Z, z.1 ∈ Ioc 0 I.T →
        V (z, ω) = covD (yAct S) (I.B z.1) k ((I.D ϰ ω m).ansatz.linear q z.1) z.2) →
      (L =ᵐ[I.P] fun ω => covD (yAct S) (I.B t) l ((I.D ϰ ω m).ansatz.linear j t) x) →
      ∀ (T : Z → Y →L[ℝ] Y), StronglyMeasurable T → ∀ (K : ℝ), (∀ z, ‖T z‖ ≤ K) →
      (∀ z ∈ D, T z = dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ i) t x z.1 z.2) →
      let F (a b c : Ω) := cutoffDerivativeTripleBand I ϰ Q k l m i j p q a b c t x
      (∀ᵐ ω ∂I.P, Integrable (fun η => F η η ω) I.P ∧
        Integrable (fun η => F η ω η) I.P ∧ Integrable (fun η => F ω η η) I.P) ∧
      ∀ ℓ : Y₂ →L[ℝ] ℝ, ∃ (X : Z × Ω → ℝ) (U : Lp ℝ 2 I.P),
        Measurable X ∧ MemLp X 2 (μ.prod I.P) ∧ U ∈ thirdChaos hI.2.1 ∧
        ((fun ω => ∫ z, X (z, ω) ∂μ) =ᵐ[I.P] U) ∧
        ((fun ω => ℓ (cutoffDerivativeWickBand I ϰ Q k l m i j p q ω t x)) =ᵐ[I.P] U) ∧
        ∀ᵐ z ∂μ, cutoffDerivativeBandSectionRows I hI.2.1 Q k l m i j p q ℓ (t, x) z
          (fun ω => X (z, ω)) := by
  classical
  intro D μ _ X V L hXm hVm hLm hX₆ hV₆ hL₆ hXe hVe hLe' T hTm K hTb hT F
  let : IsProbabilityMeasure I.P := hI.1
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  have hD : MeasurableSet D := measurableSet_Ioo.prod MeasurableSet.univ
  have hPos : ∀ z ∈ D, z.1 ∈ Ioc 0 I.T :=
    fun _ hz => ⟨hz.1.1, hz.1.2.le.trans ht.2⟩
  obtain ⟨H, hH, heH⟩ := exists_cutoffDerivative_testRows I hχ hT₀ hκ hκ₁ hI
    m j (some l) (t, x) ht hLe'
  have hS : ∀ᵐ z ∂μ, cutoffDerivativeBandJointRows I hI k l m j p q (t, x) z X V L := by
    filter_upwards [ae_restrict_mem (μ := volume) hD] with z hz
    obtain ⟨f, hf, he⟩ := exists_cutoffDerivative_testRows I hχ hT₀ hκ hκ₁ hI
      m p none z (hPos z hz) (hXe.mono fun ω hw => hw z (hPos z hz))
    obtain ⟨g, hg, hd⟩ := exists_cutoffDerivative_testRows I hχ hT₀ hκ hκ₁ hI
      m q (some k) z (hPos z hz) (hVe.mono fun ω hw => hw z (hPos z hz))
    exact ⟨f, g, H, hf, hg, hH, he, hd, heH⟩
  exact cutoffDerivative_bandSections_of_rows I hI Q k l m i j p q ht x
    X V L hXm hVm hLm hX₆ hV₆ hL₆ hXe hVe hLe' T hTm K hTb hT hS

/-- Internal. Tested cubic bands have joint source sections with exact
adjoint-column Wiener rows and exact copy-variable integrals. -/
theorem eventually_exists_cutoffDerivative_bandSections (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω) {ϰ T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → (hI : I.Admissible C₀ ϰ T₀) →
        ∀ (k l : Fin 2) (m i j p q : ℕ) {t : ℝ}, t ∈ Ioc 0 I.T → ∀ x : Torus2,
          letI : IsProbabilityMeasure I.P := hI.1
          let μ := (volume : Measure Z).restrict (Ioo 0 t ×ˢ (univ : Set Torus2))
          let F (a b c : Ω) := cutoffDerivativeTripleBand I ϰ Q k l m i j p q a b c t x
          (∀ᵐ ω ∂I.P, Integrable (fun η => F η η ω) I.P ∧
            Integrable (fun η => F η ω η) I.P ∧ Integrable (fun η => F ω η η) I.P) ∧
          ∀ ℓ : Y₂ →L[ℝ] ℝ, ∃ (X : Z × Ω → ℝ) (U : Lp ℝ 2 I.P),
            Measurable X ∧ MemLp X 2 (μ.prod I.P) ∧ U ∈ thirdChaos hI.2.1 ∧
            ((fun ω => ∫ z, X (z, ω) ∂μ) =ᵐ[I.P] U) ∧
            ((fun ω => ℓ (cutoffDerivativeWickBand I ϰ Q k l m i j p q ω t x)) =ᵐ[I.P] U) ∧
            ∀ᵐ z ∂μ, cutoffDerivativeBandSectionRows I hI.2.1 Q k l m i j p q ℓ (t, x) z
              (fun ω => X (z, ω)) := by
  classical
  filter_upwards [eventually_cutoffDerivative_bandPoint_six S hχ,
    eventually_exists_cutoffDerivative_dyadicOperator S hχ] with C₀ hMom hOp
  obtain ⟨C, _, hMom⟩ := hMom
  obtain ⟨_, _, hOp⟩ := hOp
  intro Ω _ I ϰ T₀ hT₀ hκ hκ₁ hI k l m i j p q t ht x μ F
  let : IsProbabilityMeasure I.P := hI.1
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let d := Module.finrank ℝ Y
  let D := Ioo 0 t ×ˢ (univ : Set Torus2)
  have hD : MeasurableSet D := measurableSet_Ioo.prod MeasurableSet.univ
  let : IsFiniteMeasure μ := by
    have he : μ = (volume.restrict (Ioo 0 t)).prod (volume : Measure Torus2) := by
      dsimp only [μ]
      rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
    let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo 0 t)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ofReal_lt_top⟩
    rw [he]
    infer_instance
  have hPos : ∀ z ∈ D, z.1 ∈ Ioc 0 I.T :=
    fun _ hz => ⟨hz.1.1, hz.1.2.le.trans ht.2⟩
  let J (b : ℕ) := I.T ^ (-deltaLossOf ϰ) * ((2 : ℝ) ^ b)
  let M (b : ℕ) := ofReal (Real.sqrt ((6 + 2) * (d : ℝ) * (C * J b ^ 2)))
  have hPoint (z : Z) (hz : z.1 ∈ Ioc 0 I.T) (b : ℕ) (w : Option (Fin 2)) :
      eLpNorm (fun ω => w.elim ((I.D ϰ ω m).ansatz.linear b z.1 z.2)
        (fun k => covD (yAct S) (I.B z.1) k ((I.D ϰ ω m).ansatz.linear b z.1) z.2))
        6 I.P ≤ M b := hMom I hT₀ hκ hκ₁ hI m b z hz w
  obtain ⟨X, _, hXm, _, hXe⟩ := exists_joint_cutoffDerivativeLinearBand I hχ hT₀ hκ hκ₁ hI m p k
  obtain ⟨_, V, _, hVm, hVe⟩ := exists_joint_cutoffDerivativeLinearBand I hχ hT₀ hκ hκ₁ hI m q k
  obtain ⟨_, L, _, hLm, hLe⟩ := exists_joint_cutoffDerivativeLinearBand I hχ hT₀ hκ hκ₁ hI m j l
  have hLe' := hLe.mono fun ω hw => (hw (t, x) ht).2
  have hL₆ : MemLp (fun ω => L ((t, x), ω)) 6 I.P := by
    have hB : eLpNorm (fun ω => covD (yAct S) (I.B t) l
        ((I.D ϰ ω m).ansatz.linear j t) x) 6 I.P < ∞ :=
      (hPoint (t, x) ht j (some l)).trans_lt ofReal_lt_top
    rw [← eLpNorm_congr_ae hLe'] at hB
    exact memLp_iff.2 hB
  have hX₆ : MemLp X 6 (μ.prod I.P) := by
    apply memLp_six_prod_of_uniform hXm (C := M p) ofReal_lt_top
    filter_upwards [ae_restrict_mem (μ := volume) hD] with z hz
    exact (eLpNorm_congr_ae (hXe.mono fun ω hw => (hw z (hPos z hz)).1)).le.trans
      (hPoint z (hPos z hz) p none)
  have hV₆ : MemLp V 6 (μ.prod I.P) := by
    apply memLp_six_prod_of_uniform hVm (C := M q) ofReal_lt_top
    filter_upwards [ae_restrict_mem (μ := volume) hD] with z hz
    exact (eLpNorm_congr_ae (hVe.mono fun ω hw => (hw z (hPos z hz)).2)).le.trans
      (hPoint z (hPos z hz) q (some k))
  obtain ⟨T, hTm, hTb, hT⟩ := hOp I hT₀ hI i ht x
  exact cutoffDerivative_bandSections_of_joint I hχ hT₀ hκ hκ₁ hI Q k l m i j p q ht x
    X V (fun ω => L ((t, x), ω)) hXm hVm
    (hLm.comp_measurable (measurable_const.prodMk measurable_id)) hX₆ hV₆ hL₆
    (hXe.mono fun _ hw z hz => (hw z hz).1) (hVe.mono fun _ hw z hz => (hw z hz).2)
    hLe' T hTm _ hTb hT

/-- Internal. Mixed interval moments of a joint version control the actual band's
negative temporal norm, including its almost-everywhere measurability. -/
theorem cutoffDerivativeWickBand_timeNorm_le_of_interval_moments
    (I : Inputs S χ Ω) [IsProbabilityMeasure I.P] (ϰ : ℝ)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (m i j p q : ℕ)
    (hT : 0 < I.T) (hT' : I.T ≤ 1) (hθ : 0 < thetaOf ϰ) (hθ' : thetaOf ϰ < 1)
    {r β : ℝ} (hr : 1 ≤ r) (hgap : r⁻¹ < β - (1 - thetaOf ϰ)) (hr' : 1 ≤ rOf ϰ)
    {G : Z × Ω → Y₂} (hG : StronglyMeasurable G)
    (he : ∀ᵐ ω ∂I.P, ∀ z : Z, z.1 ∈ Ioc 0 I.T →
      G (z, ω) = cutoffDerivativeWickBand I ϰ Q k l m i j p q ω z.1 z.2)
    (hInt : ∀ x : Torus2, ∀ᵐ ω ∂I.P, IntervalIntegrable (fun t => G ((t, x), ω)) volume 0 I.T)
    {C : ℝ≥0∞}
    (hInc : ∀ s t, 0 ≤ s → s ≤ t → t ≤ I.T →
      eLpNorm (fun ω => eLpNorm (fun x => ∫ u in s..t, G ((u, x), ω))
        (ofReal (rOf ϰ)) volume) (ofReal r) I.P ≤ C * ofReal ((t - s) ^ β)) :
    let N (ω : Ω) := timeNorm I ϰ (-thetaOf ϰ) (cutoffDerivativeWickBand I ϰ Q k l m i j p q ω)
    AEMeasurable N I.P ∧ eLpNorm N (ofReal r) I.P ≤
      12 * C * (1 - ((2 : ℝ≥0∞)⁻¹) ^ (β - (1 - thetaOf ϰ) - r⁻¹))⁻¹ := by
  let : MeasurableSpace Y₂ := borel Y₂
  let : BorelSpace Y₂ := ⟨rfl⟩
  intro N
  have hs : 1 ≤ ofReal (rOf ϰ) := ofReal_one ▸ ofReal_le_ofReal hr'
  have hb := eLpNorm_timeRegLrENorm_le_of_interval_moments hT hT'
    (sub_pos.mpr hθ') (sub_lt_self 1 hθ) hr hgap hs ofReal_ne_top hG.measurable hInt hInc
  let N' (ω : Ω) := timeNorm I ϰ (-thetaOf ϰ) (fun t x => G ((t, x), ω))
  have hf : N =ᵐ[I.P] N' := he.mono fun ω hω =>
    timeRegLrENorm_congr_of_neg _ (neg_lt_zero.mpr hθ) fun t ht =>
      funext fun x => (hω (t, x) ht).symm
  have hNeg : 1 - thetaOf ϰ - 1 = -thetaOf ϰ := by ring
  have hb' : AEStronglyMeasurable N' I.P ∧ eLpNorm N' (ofReal r) I.P ≤
      12 * C * (1 - ((2 : ℝ≥0∞)⁻¹) ^ (β - (1 - thetaOf ϰ) - r⁻¹))⁻¹ := by
    simpa only [hNeg, N', timeNorm] using hb
  exact ⟨hb'.1.aemeasurable.congr hf.symm, (eLpNorm_congr_ae hf).le.trans hb'.2⟩

private theorem cutoffDerivativeLinear_zero_above_cap (I : Inputs S χ Ω) (ϰ : ℝ)
    (ω : Ω) {m j : ℕ} (hj : m + 2 ≤ j) : (I.D ϰ ω m).ansatz.linear j = 0 := by
  funext t x
  have h : ¬ j ≤ m + 1 := by omega
  simp [Inputs.D, makeEnhancedData, EnhancedAnsatz.linear, h]

/-- Internal. The cubic band vanishes when a noise band lies above the cutoff cap. -/
theorem cutoffDerivativeWickBand_eq_zero_above_cap (I : Inputs S χ Ω) (ϰ : ℝ)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (m i j p q : ℕ) (ω : Ω)
    (h : m + 2 ≤ max j (max p q)) : cutoffDerivativeWickBand I ϰ Q k l m i j p q ω = 0 := by
  have hF (a b c : Ω) (t : ℝ) (x : Torus2) :
      cutoffDerivativeTripleBand I ϰ Q k l m i j p q a b c t x = 0 := by
    rcases le_max_iff.mp h with hj | hpq
    · simp [cutoffDerivativeTripleBand, cutoffDerivativeLinear_zero_above_cap I ϰ c hj,
        covD, torusPartial]
    · rcases le_max_iff.mp hpq with hp | hq
      · simp [cutoffDerivativeTripleBand, cutoffDerivativeLinear_zero_above_cap I ϰ a hp,
          dyadicDuhamel]
      · simp [cutoffDerivativeTripleBand, cutoffDerivativeLinear_zero_above_cap I ϰ b hq,
          dyadicDuhamel, covD, torusPartial]
  funext t x
  simp [cutoffDerivativeWickBand, hF]

private theorem cutoffDerivativeLinear_eq_of_plateau (I : Inputs S χ Ω) (ϰ : ℝ)
    (hχ : χ ∈ dyadicCutoffClass) (hρ : I.ρ ∈ mollifierClass) (ω : Ω)
    {m n j : ℕ} (hm : j + 3 ≤ m) (hn : j + 3 ≤ n) :
    (I.D ϰ ω m).ansatz.linear j = (I.D ϰ ω n).ansatz.linear j := by
  funext t x
  rw [cutoffLinear_eq_raw I hχ hρ, cutoffLinear_eq_raw I hχ hρ]
  simp only [cutoffLinearConn, cutoffLinearHiggs,
    cutoffLinearBlock_eq_unregulated _ _ hχ hρ hm,
    cutoffLinearBlock_eq_unregulated _ _ hχ hρ hn]

/-- Internal. All three copies of a cubic band stabilize once every noise band is on
the fine-cutoff plateau. -/
theorem cutoffDerivativeWickBand_eq_of_plateau (I : Inputs S χ Ω) (ϰ : ℝ)
    (hχ : χ ∈ dyadicCutoffClass) (hρ : I.ρ ∈ mollifierClass)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (i j p q : ℕ) (ω : Ω) {m n : ℕ}
    (hm : max j (max p q) + 3 ≤ m) (hn : max j (max p q) + 3 ≤ n) :
    cutoffDerivativeWickBand I ϰ Q k l m i j p q ω =
      cutoffDerivativeWickBand I ϰ Q k l n i j p q ω := by
  have hj : j ≤ max j (max p q) := le_max_left _ _
  have hp : p ≤ max j (max p q) := (le_max_left _ _).trans (le_max_right _ _)
  have hq : q ≤ max j (max p q) := (le_max_right _ _).trans (le_max_right _ _)
  have hF (a b c : Ω) (t : ℝ) (x : Torus2) :
      cutoffDerivativeTripleBand I ϰ Q k l m i j p q a b c t x =
        cutoffDerivativeTripleBand I ϰ Q k l n i j p q a b c t x := by
    unfold cutoffDerivativeTripleBand
    rw [cutoffDerivativeLinear_eq_of_plateau I ϰ hχ hρ a (by omega) (by omega : p + 3 ≤ n),
      cutoffDerivativeLinear_eq_of_plateau I ϰ hχ hρ b (by omega) (by omega : q + 3 ≤ n),
      cutoffDerivativeLinear_eq_of_plateau I ϰ hχ hρ c (by omega) (by omega : j + 3 ≤ n)]
  funext t x
  simp only [cutoffDerivativeWickBand, hF]

/-- Internal. A bound uniform over cutoffs at one band passes to the cutoff supremum
with the factor for the five relevant cutoffs. -/
theorem cutoffDerivativeWickBand_iSup_timeNorm_le (I : Inputs S χ Ω) (ϰ : ℝ)
    (hχ : χ ∈ dyadicCutoffClass) (hρ : I.ρ ∈ mollifierClass)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (i j p q : ℕ)
    {r B : ℝ≥0∞} (hr : 1 ≤ r)
    (hMeas : ∀ m, AEMeasurable (fun ω => timeNorm I ϰ (-thetaOf ϰ)
      (cutoffDerivativeWickBand I ϰ Q k l m i j p q ω)) I.P)
    (hBound : ∀ m, eLpNorm (fun ω => timeNorm I ϰ (-thetaOf ϰ)
      (cutoffDerivativeWickBand I ϰ Q k l m i j p q ω)) r I.P ≤ B) :
    let U (ω : Ω) := ⨆ m, timeNorm I ϰ (-thetaOf ϰ)
      (cutoffDerivativeWickBand I ϰ Q k l m i j p q ω)
    AEMeasurable U I.P ∧ eLpNorm U r I.P ≤ 5 * B := by
  intro U
  have hZero : timeNorm I ϰ (-thetaOf ϰ) (0 : ℝ → Torus2 → Y₂) = 0 := by
    have h := timeRegLrENorm_smul I.T (-thetaOf ϰ) (ofReal (rOf ϰ))
      (0 : ℝ) (0 : ℝ → Torus2 → Y₂)
    simpa only [timeNorm, zero_smul, enorm_zero, zero_mul] using h
  refine eLpNorm_iSup_le_of_dyadic_cutoff_plateau hr (max j (max p q))
    (fun m ω => timeNorm I ϰ (-thetaOf ϰ) (cutoffDerivativeWickBand I ϰ Q k l m i j p q ω))
    hMeas ?_ ?_ hBound
  · intro m hm
    exact ae_of_all _ fun ω => by
      change timeNorm I ϰ (-thetaOf ϰ) (cutoffDerivativeWickBand I ϰ Q k l m i j p q ω) = 0
      rw [cutoffDerivativeWickBand_eq_zero_above_cap I ϰ Q k l m i j p q ω hm, hZero]
  · intro m hm
    exact ae_of_all _ fun ω => congrArg (timeNorm I ϰ (-thetaOf ϰ))
      (cutoffDerivativeWickBand_eq_of_plateau I ϰ hχ hρ Q k l i j p q ω hm le_rfl)

end Cutoff

/-- Internal. Moment bounds with geometric decay in the maximum of four indices
can be summed over all four dyadic bands. -/
theorem cutoffWick_eLpNorm_tsum_four_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} (hp : 1 ≤ p) {q B : ℝ≥0∞} (hq : q < 1)
    (U : (ℕ × ℕ × ℕ × ℕ) → Ω → ℝ≥0∞) (hM : ∀ i, AEMeasurable (U i) P)
    (hU : ∀ i, eLpNorm (U i) (ofReal p) P ≤
      B * (q ^ 4) ^ max i.1 (max i.2.1 (max i.2.2.1 i.2.2.2))) :
    eLpNorm (fun ω => ∑' i, U i ω) (ofReal p) P ≤ B * ((1 - q)⁻¹) ^ 4 := by
  let e₂ := Nat.pairEquiv.symm
  let e₃ := e₂.trans ((Equiv.refl ℕ).prodCongr e₂)
  let e := e₂.trans ((Equiv.refl ℕ).prodCongr e₃)
  let V (n : ℕ) := (hM (e n)).mk (U (e n))
  let b (i : ℕ × ℕ × ℕ × ℕ) := B * (q ^ 4) ^ max i.1 (max i.2.1 (max i.2.2.1 i.2.2.2))
  have hV (n : ℕ) : U (e n) =ᵐ[P] V n := (hM (e n)).ae_eq_mk
  have he : (fun ω => ∑' i, U i ω) =ᵐ[P] fun ω => ∑' n, V n ω := by
    filter_upwards [ae_all_iff.2 hV] with ω hω
    rw [← e.tsum_eq (fun i => U i ω)]
    exact tsum_congr hω
  rw [eLpNorm_congr_ae he]
  have hSum : eLpNorm (fun ω => ∑' n, V n ω) (ofReal p) P ≤ ∑' n, b (e n) := by
    have h := eLpNorm_tsum_weighted_iSup_ennreal_le (ι := fun _ => Unit)
      (D := fun n _ => V n) (fun n _ => (hM (e n)).measurable_mk) hp (fun _ => 1) (b ∘ e)
      (fun _ => ENNReal.one_ne_top)
      (fun n _ => (eLpNorm_congr_ae (hV n).symm).le.trans (hU (e n)))
    simpa only [iSup_unique, one_mul, Fintype.card_unit, Nat.cast_one, ENNReal.one_rpow,
      Function.comp_apply] using h
  refine hSum.trans ?_
  rw [e.tsum_eq b]
  exact (ENNReal.tsum_mul_left.trans_le
    (mul_le_mul_right (cutoffWick_tsum_pow_max_four_le hq).1 _))

/-- Internal. Finite cutoff sums with a bandwise plateau inherit the supremum moment
and the almost sure two-cutoff limit from a summable moment majorant. -/
theorem cutoffWick_control_of_summable_plateau {Ω ι H : Type*}
    [MeasurableSpace Ω] [Countable ι] [AddCommGroup H]
    {P : Measure Ω} [IsProbabilityMeasure P] (N : H → ℝ≥0∞)
    (hZero : N 0 = 0) (hAdd : ∀ x y, N (x + y) ≤ N x + N y)
    (hSub : ∀ x y, N (x - y) ≤ N x + N y)
    (s : ℕ → Finset ι) (B : ι → ℕ → Ω → H)
    (hCap : ∀ m i, i ∉ s m → ∀ ω, B i m ω = 0)
    (hPlateau : ∀ i, ∃ M : ℕ, ∀ m ≥ M, ∀ ω, B i m ω = B i M ω)
    (hMeas : ∀ m, AEMeasurable (fun ω => N (∑ i ∈ s m, B i m ω)) P)
    {C : ℝ} (hMom : Moment P (fun ω => ∑' i, ⨆ m, N (B i m ω)) 3 C) :
    Control P (fun ω m => ∑ i ∈ s m, B i m ω) N 3 C := by
  classical
  let U (ω : Ω) := ∑' i, ⨆ m, N (B i m ω)
  have hU : AEMeasurable U P := hMom.1
  have hFin : ∀ᵐ ω ∂P, U ω < ∞ := by
    have h₂ := hMom.2 2 le_rfl
    have h₁ : (∫⁻ ω, U ω ∂P) ≤ eLpNorm U (ofReal 2) P := by
      have h := eLpNorm_le_eLpNorm_of_exponent_le (μ := P) (f := U)
        (by norm_num : (1 : ℝ≥0∞) ≤ ofReal 2)
      rw [eLpNorm_one_eq_lintegral_enorm hU.aestronglyMeasurable] at h
      simpa only [enorm_eq_self] using h
    exact ae_lt_top' hU (h₁.trans_lt (h₂.trans_lt ofReal_lt_top)).ne
  have hSum (r : Finset ι) (f : ι → H) : N (∑ i ∈ r, f i) ≤ ∑ i ∈ r, N (f i) := by
    induction r using Finset.induction_on with
    | empty => simp [hZero]
    | insert i r hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (hAdd _ _).trans (add_le_add_right ih _)
  let S (ω : Ω) := ⨆ m, N (∑ i ∈ s m, B i m ω)
  have hS : AEMeasurable S P := AEMeasurable.iSup hMeas
  have hDom (ω : Ω) : S ω ≤ U ω := by
    refine iSup_le fun m => (hSum (s m) fun i => B i m ω).trans ?_
    refine (Finset.sum_le_sum fun i _ => le_iSup (fun m => N (B i m ω)) m).trans ?_
    change _ ≤ ∑' i, ⨆ n, N (B i n ω)
    rw [tsum_eq_iSup_sum]
    exact le_iSup (fun r : Finset ι => ∑ i ∈ r, ⨆ n, N (B i n ω)) (s m)
  refine ⟨⟨hS, fun p hp => ?_⟩, hMeas, ?_⟩
  · exact (eLpNorm_mono_enorm_ae hS.aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa only [enorm_eq_self] using hDom ω)).trans (hMom.2 p hp)
  · filter_upwards [hFin] with ω hω
    change U ω < ∞ at hω
    let u (i : ι) := ⨆ m, N (B i m ω)
    have hTail := ENNReal.tendsto_tsum_compl_atTop_zero (f := u) hω.ne
    have hTail₂ : Tendsto (fun r : Finset ι => 2 * ∑' i : {i // i ∉ r}, u i) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul hTail (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
    apply tendsto_order.2
    refine ⟨fun a ha => (not_lt_of_ge (zero_le : 0 ≤ a) ha).elim, fun a ha => ?_⟩
    obtain ⟨r, hr⟩ := ((tendsto_order.1 hTail₂).2 a ha).exists
    choose M hM using hPlateau
    let n₀ := r.sup M
    filter_upwards [eventually_ge_atTop (n₀, n₀)] with mm hm
    let v := s mm.1 ∪ s mm.2
    have hExtend (k : ℕ) (hk : s k ⊆ v) :
        (∑ i ∈ s k, B i k ω) = ∑ i ∈ v, B i k ω :=
      Finset.sum_subset hk fun i _ hi => hCap k i hi ω
    rw [hExtend mm.1 Finset.subset_union_left, hExtend mm.2 Finset.subset_union_right,
      ← Finset.sum_sub_distrib]
    have hRemove :
        (∑ i ∈ v \ r, (B i mm.1 ω - B i mm.2 ω)) =
          ∑ i ∈ v, (B i mm.1 ω - B i mm.2 ω) := by
      apply Finset.sum_subset Finset.sdiff_subset
      intro i hi he
      have hir : i ∈ r := by
        by_contra h
        exact he (Finset.mem_sdiff.2 ⟨hi, h⟩)
      have hh : M i ≤ n₀ := Finset.le_sup hir
      rw [hM i mm.1 (hh.trans hm.1), hM i mm.2 (hh.trans hm.2), sub_self]
    rw [← hRemove]
    have hSumTail : (∑ i ∈ v \ r, u i) ≤ ∑' i : {i // i ∉ r}, u i := by
      let S := ({ i | i ∉ r } : Set ι)
      change _ ≤ ∑' i : S, u i
      rw [tsum_subtype S u, tsum_eq_iSup_sum]
      refine le_iSup_of_le (v \ r) ?_
      apply Finset.sum_le_sum
      intro i hi
      rw [indicator_of_mem (show i ∈ S from (Finset.mem_sdiff.1 hi).2)]
    calc
      _ ≤ ∑ i ∈ v \ r, N (B i mm.1 ω - B i mm.2 ω) := hSum _ _
      _ ≤ ∑ i ∈ v \ r, (u i + u i) := Finset.sum_le_sum fun i _ =>
        (hSub _ _).trans (add_le_add (le_iSup (fun m => N (B i m ω)) mm.1)
          (le_iSup (fun m => N (B i m ω)) mm.2))
      _ = 2 * ∑ i ∈ v \ r, u i := by rw [Finset.sum_add_distrib, two_mul]
      _ < a := (mul_le_mul_right hSumTail _).trans_lt hr

end YangMillsGlobal.Proofs.CutoffEnhancement
