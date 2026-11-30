/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalKernelCovariantRowBounds
public import YangMillsGlobal.Stochastic.CylindricalKernelInitialRegulator
public import YangMillsGlobal.Stochastic.CylindricalKernelTerminalRegulator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import YangMillsGlobal.Heat.CurvatureKernelBounds
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Stochastic.CylindricalKernelGaussianBounds

/-! # Mean-square continuity in the positive cutoff scale -/

public section

section

open Set
open scoped ContDiff ENNReal NNReal

namespace YangMillsGlobal

private local instance : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

private theorem exists_bound_torusHeatKernel_cutoffScale {δ T : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ≥0, ∀ τ ∈ Icc δ T, ∀ y, ‖torusHeatKernel τ y‖ ≤ (C : ℝ) := by
  let A : Set (ℝ × (Fin 2 → ℝ)) := Icc δ T ×ˢ Icc 0 (fun _ => 2 * Real.pi)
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

variable {Y : Type*} [NormedAddCommGroup Y]
  [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y]

omit [FiniteDimensional ℝ Y] in
/-- A uniform flat heat comparison controls the scale difference at every
positive source time, including arbitrarily close to source time zero. -/
theorem exists_regularizedCovariantHeatKernel_initial_scale_le_of_heat_envelope
    [FiniteDimensional ℝ Y]
    {T ε₀ ε₁ : ℝ} (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hε₀ : 0 < ε₀) (G : ℝ≥0)
    (hEnv : ∀ b ∈ Ioc 0 T, ∀ r ∈ Ioo 0 b, ∀ x y : Torus2,
      ‖K r y b x‖ ≤ (G : ℝ) * torusHeatKernel (b - r) (x - y)) :
    ∃ C : ℝ≥0, ∀ ε ∈ Icc ε₀ ε₁, ∀ ε' ∈ Icc ε₀ ε₁, ∀ b ∈ Ioc 0 T,
      ∀ r ∈ Ioc 0 b, ∀ x y : Torus2,
        ‖regularizedCovariantHeatKernel K ρ ε b x r y -
          regularizedCovariantHeatKernel K ρ ε' b x r y‖ ≤ (C : ℝ) * |ε - ε'| := by
  obtain ⟨A, hA⟩ :=
    exists_lipschitzOnWith_deriv_rhoEps_joint (ε₁ := ε₁) (a := 0) (b := T) hρ hε₀
  obtain ⟨D, hD⟩ := exists_bound_torusHeatKernel_cutoffScale (T := T) (sq_pos_of_pos hε₀)
  refine ⟨A * (G * D), fun ε hε ε' hε' b hb r hr x y => ?_⟩
  have hLag : b - r ∈ Icc (0 : ℝ) T :=
    ⟨sub_nonneg.2 hr.2, (sub_le_self _ hr.1.le).trans hb.2⟩
  have hscale : |deriv (rhoEps ρ ε) (b - r) - deriv (rhoEps ρ ε') (b - r)| ≤
      (A : ℝ) * |ε - ε'| := by
    have h := hA.dist_le_mul (ε, b - r) ⟨hε, hLag⟩ (ε', b - r) ⟨hε', hLag⟩
    simpa only [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg (ε - ε'))] using h
  by_cases hsmall : b - r ≤ ε₀ ^ 2
  · have h₁ : b - r ≤ ε ^ 2 := hsmall.trans (pow_le_pow_left₀ hε₀.le hε.1 2)
    have h₂ : b - r ≤ ε' ^ 2 := hsmall.trans (pow_le_pow_left₀ hε₀.le hε'.1 2)
    simp only [regularizedCovariantHeatKernel,
      deriv_rhoEps_eq_zero_of_mem_Icc hρ (hε₀.trans_le hε.1) ⟨hLag.1, h₁⟩,
      deriv_rhoEps_eq_zero_of_mem_Icc hρ (hε₀.trans_le hε'.1) ⟨hLag.1, h₂⟩,
      zero_smul, sub_self, norm_zero]
    positivity
  · have hlarge : ε₀ ^ 2 < b - r := lt_of_not_ge hsmall
    have hrb : r < b := sub_pos.1 ((sq_pos_of_pos hε₀).trans hlarge)
    have hFlat := hD (b - r) ⟨hlarge.le, hLag.2⟩ (x - y)
    rw [Real.norm_of_nonneg (torusHeatKernel_pos (sub_pos.2 hrb) _).le] at hFlat
    have hK : ‖K r y b x‖ ≤ (G : ℝ) * (D : ℝ) :=
      (hEnv b hb r ⟨hr.1, hrb⟩ x y).trans (mul_le_mul_of_nonneg_left hFlat G.coe_nonneg)
    rw [regularizedCovariantHeatKernel, regularizedCovariantHeatKernel, ← sub_smul,
      norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ ((A : ℝ) * |ε - ε'|) * ((G : ℝ) * (D : ℝ)) :=
        mul_le_mul hscale hK (norm_nonneg _) (mul_nonneg A.coe_nonneg (abs_nonneg _))
      _ = _ := by push_cast; ring

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]

/-- The actual scalar covariant kernel has a common positive-scale bound
along the entire initial noise interval. -/
theorem IsCovHeatKernel.exists_regularizedCovariantHeatKernel_initial_scale_le
    (act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T ε₀ ε₁ : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {p : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hp : IsCovHeatKernel act T B p)
    (hB : ∀ r ∈ Ioc (0 : ℝ) T, ContDiff ℝ 1 (B r ∘ torusProj))
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hε₀ : 0 < ε₀) :
    ∃ C : ℝ≥0, ∀ ε ∈ Icc ε₀ ε₁, ∀ ε' ∈ Icc ε₀ ε₁, ∀ b ∈ Ioc 0 T,
      ∀ r ∈ Ioc 0 b, ∀ x y : Torus2,
        ‖regularizedCovariantHeatKernel p ρ ε b x r y -
          regularizedCovariantHeatKernel p ρ ε' b x r y‖ ≤ (C : ℝ) * |ε - ε'| := by
  apply exists_regularizedCovariantHeatKernel_initial_scale_le_of_heat_envelope p hρ hε₀ 1
  intro b hb r hr x y
  simp only [NNReal.coe_one, one_mul]
  exact Proofs.norm_isCovHeatKernel_le_torusHeatKernel_of_skew act hskew hp hr.1 hr.2 hb.2
    (fun s hs => hB s ⟨hr.1.trans hs.1, hs.2.le.trans hb.2⟩) y x

end YangMillsGlobal

end

section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace YangMillsGlobal

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
  {μ : Measure Ω} {W : Ω → ℝ → TestDual Y} [IsProbabilityMeasure μ]

/-- An operator norm bound on the difference of the actual kernel rows
controls the second moment of their vector integrals against the same noise. -/
private theorem IsCylindricalWiener.integral_sq_norm_sub_vecIntegral_le_of_kernel_diff
    (hW : IsCylindricalWiener 𝓕 μ W)
    {J J' : ℝ → Torus2 → Y →L[ℝ] Y} {r t M : ℝ} (hrt : r ≤ t)
    (F G : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    (hF : ∀ j, (F j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn J j r t)
    (hG : ∀ j, (G j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn J' j r t)
    (hM : ∀ s ∈ Ioc r t, ∀ y, ‖J s y - J' s y‖ ≤ M) :
    ∫ ω, ‖hW.cylindricalVectorIntegral F ω - hW.cylindricalVectorIntegral G ω‖ ^ 2 ∂μ ≤
      (Module.finrank ℝ Y : ℝ) * M ^ 2 * ((t - r) * ((volume : Measure Torus2) univ).toReal) := by
  let V := ((volume : Measure Torus2) univ).toReal
  rw [hW.integral_sq_norm_sub_cylindricalVectorIntegral F G]
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc r t
  have hDm : MeasurableSet D := measurableSet_Ioc.preimage measurable_fst
  have hvol : volume D =
      ENNReal.ofReal (t - r) * (volume : Measure Torus2) univ := by
    have hset : D = Ioc r t ×ˢ (univ : Set Torus2) := by ext; simp [D]
    rw [hset, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
  have hDfin : volume D ≠ ∞ := by
    rw [hvol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hDvol : (volume D).toReal = (t - r) * V := by
    rw [hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hrt)]
  have hCj (j : Fin (Module.finrank ℝ Y)) : ‖F j - G j‖ ^ 2 ≤ M ^ 2 * ((t - r) * V) := by
    let ν : Measure (ℝ × Torus2) := volume
    let H : Lp Y 2 ν := (F j : Lp Y 2 ν) - (G j : Lp Y 2 ν)
    have hnorm : ‖F j - G j‖ ^ 2 = ∫ z, ‖H z‖ ^ 2 ∂ν := by
      change ‖H‖ ^ 2 = _
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [real_inner_self_eq_norm_sq]
    have hH : Integrable (fun z => ‖H z‖ ^ 2) ν :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable H)).1 (Lp.memLp H)
    have hconst : Integrable (D.indicator (fun _ => M ^ 2)) ν :=
      (integrable_indicator_iff hDm).2 (integrableOn_const (C := M ^ 2) hDfin (by finiteness))
    have hle : ∀ᵐ z ∂ν, ‖H z‖ ^ 2 ≤ D.indicator (fun _ => M ^ 2) z := by
      filter_upwards [Lp.coeFn_sub (F j : Lp Y 2 ν) (G j : Lp Y 2 ν), hF j, hG j]
        with z hz hFz hGz
      change H z = (F j : Lp Y 2 ν) z - (G j : Lp Y 2 ν) z at hz
      rw [hz, hFz, hGz]
      by_cases hzD : z ∈ D
      · have hs : z.1 ∈ Ioc r t := hzD
        have hzD' : z ∈ Prod.fst ⁻¹' Ioc r t := hzD
        rw [indicator_of_mem hzD]
        simp only [cylindricalKernelRowOn, indicator_of_mem hzD', cylindricalKernelRow_eq_adjoint,
          ← sub_apply, ← map_sub]
        have hrow := hM z.1 hs z.2
        have hnorm : ‖(J z.1 z.2 - J' z.1 z.2).adjoint (stdOrthonormalBasis ℝ Y j)‖ ≤ M := by
          calc
            _ ≤ ‖(J z.1 z.2 - J' z.1 z.2).adjoint‖ * ‖stdOrthonormalBasis ℝ Y j‖ :=
              (J z.1 z.2 - J' z.1 z.2).adjoint.le_opNorm _
            _ = ‖J z.1 z.2 - J' z.1 z.2‖ := by
              rw [ContinuousLinearMap.adjoint.norm_map, (stdOrthonormalBasis ℝ Y).norm_eq_one j,
                mul_one]
            _ ≤ M := hrow
        exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      · have hzD' : z ∉ Prod.fst ⁻¹' Ioc r t := hzD
        simp [cylindricalKernelRowOn, indicator_of_notMem hzD, indicator_of_notMem hzD']
    calc
      _ = ∫ z, ‖H z‖ ^ 2 ∂ν := hnorm
      _ ≤ ∫ z, D.indicator (fun _ => M ^ 2) z ∂ν := integral_mono_ae hH hconst hle
      _ = (volume D).toReal * M ^ 2 := by
        rw [integral_indicator hDm, setIntegral_const, smul_eq_mul, measureReal_def]
      _ = M ^ 2 * ((t - r) * V) := by rw [hDvol, mul_comm ((t - r) * V)]
  calc
    _ ≤ ∑ _j : Fin (Module.finrank ℝ Y), M ^ 2 * ((t - r) * V) :=
      Finset.sum_le_sum fun j _ => hCj j
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [V]
      ring

end YangMillsGlobal

end


section

namespace YangMillsGlobal

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
  {μ : Measure Ω} {W : Ω → ℝ → TestDual Y} [IsProbabilityMeasure μ]

/-- Same-noise mean-square variation with the cutoff scale on a compact positive-gap slab. -/
theorem IsCylindricalWiener.exists_integral_sq_norm_regularizedNoise_scale_le
    (hW : IsCylindricalWiener 𝓕 μ W)
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T r₀ δ ε₀ ε₁ : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsFundamentalSolOn L T K)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hr₀ : 0 < r₀) (hrT : r₀ ≤ T) (hδ : 0 < δ) (hε₀ : 0 < ε₀) :
    ∃ C : ℝ≥0, ∀ ε ∈ Icc ε₀ ε₁, ∀ ε' ∈ Icc ε₀ ε₁, ∀ b ∈ Icc r₀ T,
      ∀ x : Fin 2 → ℝ, (∀ j, x j ∈ Icc 0 (2 * Real.pi)) →
      ∀ r t : ℝ≥0, r₀ ≤ (r : ℝ) → r ≤ t → (t : ℝ) + δ ≤ b →
        ∫ ω, ‖noisePathIntegral (W ω)
              (regularizedCovariantHeatKernel K ρ ε b (torusProj x)) r t -
            noisePathIntegral (W ω)
              (regularizedCovariantHeatKernel K ρ ε' b (torusProj x)) r t‖ ^ 2 ∂μ ≤
          (C : ℝ) * |ε - ε'| ^ 2 := by
  obtain ⟨C₀, hC₀⟩ := exists_regularizedCovariantHeatKernel_scale_lipschitz
    (ε₁ := ε₁) hK hρ hr₀ hrT hδ hε₀
  let V := ((volume : Measure Torus2) univ).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hT := hr₀.trans_le hrT
  refine ⟨C₀ ^ 2 * (Module.finrank ℝ Y : ℝ≥0) * (T * V).toNNReal, ?_⟩
  intro ε hε ε' hε' b hb x hx r t hr hrt hgap
  let J := regularizedCovariantHeatKernel K ρ ε b (torusProj x)
  let J' := regularizedCovariantHeatKernel K ρ ε' b (torusProj x)
  have hlt : (t : ℝ) < b := by linarith only [hgap, hδ]
  have hI : Icc (r : ℝ) (t : ℝ) ⊆ Ioo (0 : ℝ) b :=
    fun s hs => ⟨hr₀.trans_le (hr.trans hs.1), hs.2.trans_lt hlt⟩
  obtain ⟨F, hF, hFeq⟩ := hW.exists_ae_noisePathIntegral_eq_cylindricalVectorIntegral
    (K := J) isOpen_Ioo hrt hI
    (contDiffOn_regularizedCovariantHeatKernel_source hK hρ ε hb.2 x)
  obtain ⟨G, hG, hGeq⟩ := hW.exists_ae_noisePathIntegral_eq_cylindricalVectorIntegral
    (K := J') isOpen_Ioo hrt hI
    (contDiffOn_regularizedCovariantHeatKernel_source hK hρ ε' hb.2 x)
  let M : ℝ := (C₀ : ℝ) * |ε - ε'|
  have hM (s : ℝ) (hs : s ∈ Ioc (r : ℝ) (t : ℝ)) (y : Torus2) :
      ‖J s y - J' s y‖ ≤ M :=
    hC₀ ε hε ε' hε' b hb s
      ⟨hr.trans hs.1.le, hs.2.trans (hlt.le.trans hb.2)⟩ (by linarith [hs.2]) x hx y
  calc
    _ = ∫ ω, ‖hW.cylindricalVectorIntegral F ω - hW.cylindricalVectorIntegral G ω‖ ^ 2 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hFeq, hGeq] with ω h1 h2
      change ‖noisePathIntegral (W ω) J r t - noisePathIntegral (W ω) J' r t‖ ^ 2 = _
      rw [h1, h2]
    _ ≤ (Module.finrank ℝ Y : ℝ) * M ^ 2 * (((t : ℝ) - (r : ℝ)) * V) :=
      hW.integral_sq_norm_sub_vecIntegral_le_of_kernel_diff (by exact_mod_cast hrt) F G hF hG hM
    _ ≤ (Module.finrank ℝ Y : ℝ) * M ^ 2 * (T * V) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hV) (by positivity)
      linarith [r.2, hlt, hb.2]
    _ = _ := by
      push_cast
      rw [Real.coe_toNNReal _ (mul_nonneg hT.le hV)]
      dsimp only [M]
      ring

end YangMillsGlobal

end

section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace YangMillsGlobal

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The full terminal interval reduces to one common window for all scales in
the chosen compact positive cutoff interval. -/
theorem noisePathIntegral_regularizedCovariantHeatKernel_eq_cutoff_window
    (w : ℝ → TestDual Y) (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε₀ ε₁ ε r b : ℝ}
    (hε₀ : 0 < ε₀) (hε : ε ∈ Icc ε₀ ε₁) (x : Torus2) (hrb : r ≤ b) :
    noisePathIntegral w (regularizedCovariantHeatKernel K ρ ε b x) r b =
      noisePathIntegral w (regularizedCovariantHeatKernel K ρ ε b x)
        (max r (b - 2 * ε₁ ^ 2)) (max r (b - ε₀ ^ 2)) := by
  have hεpos : 0 < ε := hε₀.trans_le hε.1
  have h₀ : ε₀ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ hε₀.le hε.1 2
  have h₁ : ε ^ 2 ≤ ε₁ ^ 2 := pow_le_pow_left₀ hεpos.le hε.2 2
  have hlu : max r (b - 2 * ε₁ ^ 2) ≤ max r (b - ε₀ ^ 2) :=
    max_le_max le_rfl (by linarith [sq_nonneg ε₁])
  have hub : max r (b - ε₀ ^ 2) ≤ b := max_le hrb (by linarith [sq_nonneg ε₀])
  have hlow :
      noisePathIntegral w (regularizedCovariantHeatKernel K ρ ε b x) r b =
        noisePathIntegral w (regularizedCovariantHeatKernel K ρ ε b x)
          (max r (b - 2 * ε₁ ^ 2)) b := by
    rcases le_total r (b - 2 * ε₁ ^ 2) with h | h
    · rw [max_eq_right h]
      exact noisePathIntegral_regularizedCovariantHeatKernel_eq_of_lower w K hρ hεpos x h
        (by linarith [sq_nonneg ε₁]) (by linarith)
    · rw [max_eq_left h]
  exact hlow.trans (noisePathIntegral_regularizedCovariantHeatKernel_eq_of_upper w K hρ hεpos
    x hlu hub (by linarith [le_max_right r (b - ε₀ ^ 2)]))

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
  {μ : Measure Ω} {W : Ω → ℝ → TestDual Y} [IsProbabilityMeasure μ]

/-- Same-noise cutoff variation up to the actual terminal endpoint. The
regulator removes the terminal strip before the positive-gap isometry is used. -/
theorem IsCylindricalWiener.exists_integral_sq_norm_regularizedNoise_fullTerminal_scale_le
    (hW : IsCylindricalWiener 𝓕 μ W)
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T r₀ ε₀ ε₁ : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsFundamentalSolOn L T K)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hr₀ : 0 < r₀) (hrT : r₀ ≤ T) (hε₀ : 0 < ε₀) :
    ∃ C : ℝ≥0, ∀ ε ∈ Icc ε₀ ε₁, ∀ ε' ∈ Icc ε₀ ε₁, ∀ b ∈ Icc r₀ T,
      ∀ x : Fin 2 → ℝ, (∀ j, x j ∈ Icc 0 (2 * Real.pi)) →
      ∀ r : ℝ≥0, r₀ ≤ (r : ℝ) → (r : ℝ) ≤ b →
        ∫ ω, ‖noisePathIntegral (W ω)
              (regularizedCovariantHeatKernel K ρ ε b (torusProj x)) r b -
            noisePathIntegral (W ω)
              (regularizedCovariantHeatKernel K ρ ε' b (torusProj x)) r b‖ ^ 2 ∂μ ≤
          (C : ℝ) * |ε - ε'| ^ 2 := by
  obtain ⟨C, hC⟩ := hW.exists_integral_sq_norm_regularizedNoise_scale_le
    (ε₁ := ε₁) hK hρ hr₀ hrT (sq_pos_of_pos hε₀) hε₀
  refine ⟨C, ?_⟩
  intro ε hε ε' hε' b hb x hx r hr hrb
  by_cases hru : (r : ℝ) ≤ b - ε₀ ^ 2
  · let l : ℝ≥0 := ⟨max (r : ℝ) (b - 2 * ε₁ ^ 2), r.2.trans (le_max_left _ _)⟩
    let u : ℝ≥0 := ⟨b - ε₀ ^ 2, r.2.trans hru⟩
    have h₀ : ε₀ ^ 2 ≤ ε₁ ^ 2 := pow_le_pow_left₀ hε₀.le (hε.1.trans hε.2) 2
    have hlu : l ≤ u := by
      change max (r : ℝ) (b - 2 * ε₁ ^ 2) ≤ b - ε₀ ^ 2
      exact max_le hru (by linarith [sq_nonneg ε₁])
    have hl₀ : r₀ ≤ (l : ℝ) := hr.trans (le_max_left _ _)
    have hub : (u : ℝ) + ε₀ ^ 2 ≤ b := by change b - ε₀ ^ 2 + ε₀ ^ 2 ≤ b; linarith
    refine (le_of_eq ?_).trans (hC ε hε ε' hε' b hb x hx l u hl₀ hlu hub)
    apply integral_congr_ae
    filter_upwards with ω
    rw [noisePathIntegral_regularizedCovariantHeatKernel_eq_cutoff_window
          (W ω) K hρ hε₀ hε (torusProj x) hrb,
        noisePathIntegral_regularizedCovariantHeatKernel_eq_cutoff_window
          (W ω) K hρ hε₀ hε' (torusProj x) hrb, max_eq_right hru]
    rfl
  · have hshort : b - (r : ℝ) ≤ ε₀ ^ 2 := by linarith
    have hgap (e : ℝ) (he : e ∈ Icc ε₀ ε₁) : b - (r : ℝ) ≤ e ^ 2 :=
      hshort.trans (pow_le_pow_left₀ hε₀.le he.1 2)
    have hz (e : ℝ) (he : e ∈ Icc ε₀ ε₁) (ω : Ω) :
        noisePathIntegral (W ω) (regularizedCovariantHeatKernel K ρ e b (torusProj x)) r b = 0 :=
      noisePathIntegral_regularizedCovariantHeatKernel_eq_zero_of_short (W ω) K hρ
        (hε₀.trans_le he.1) (torusProj x) hrb (hgap e he)
    simp only [hz ε hε, hz ε' hε', sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      integral_zero]
    exact mul_nonneg C.2 (sq_nonneg _)

end YangMillsGlobal


end

section

namespace YangMillsGlobal

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

variable {𝔤 Y : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
  {μ : Measure Ω} {W : Ω → ℝ → TestDual Y} [IsProbabilityMeasure μ]

omit [MeasurableSpace Y] [BorelSpace Y] in
private theorem IsCylindricalWiener.exists_integral_sq_norm_initialNoise_scale_le_of_heat_envelope
    (hW : IsCylindricalWiener 𝓕 μ W)
    {T ε₀ ε₁ : ℝ} (p : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hε₀ : 0 < ε₀) (G : ℝ≥0)
    (hEnv : ∀ b ∈ Ioc 0 T, ∀ r ∈ Ioo 0 b, ∀ x y : Torus2,
      ‖p r y b x‖ ≤ (G : ℝ) * torusHeatKernel (b - r) (x - y))
    (hNoise : ∀ ε : ℝ, 0 < ε → ∀ b ∈ Ioc 0 T, ∀ x : Torus2,
      let J := regularizedCovariantHeatKernel p ρ ε b x
      ∃ F : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y,
        (∀ j, (F j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn J j 0 b) ∧
        ∀ᵐ ω ∂μ, Tendsto (fun r => noisePathIntegral (W ω) J r b) (𝓝[>] (0 : ℝ))
          (𝓝 (hW.cylindricalVectorIntegral F ω))) :
    ∃ C : ℝ≥0, ∀ ε ∈ Icc ε₀ ε₁, ∀ ε' ∈ Icc ε₀ ε₁, ∀ b ∈ Ioc 0 T, ∀ x : Torus2,
      ∀ U U' : Ω → Y,
        (∀ᵐ ω ∂μ, Tendsto
          (fun r => noisePathIntegral (W ω) (regularizedCovariantHeatKernel p ρ ε b x) r b)
          (𝓝[>] 0) (𝓝 (U ω))) →
        (∀ᵐ ω ∂μ, Tendsto
          (fun r => noisePathIntegral (W ω) (regularizedCovariantHeatKernel p ρ ε' b x) r b)
          (𝓝[>] 0) (𝓝 (U' ω))) →
        ∫ ω, ‖U ω - U' ω‖ ^ 2 ∂μ ≤ (C : ℝ) * |ε - ε'| ^ 2 := by
  obtain ⟨D, hD⟩ := exists_regularizedCovariantHeatKernel_initial_scale_le_of_heat_envelope
    (ε₁ := ε₁) p hρ hε₀ G hEnv
  let V := ((volume : Measure Torus2) univ).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨(Module.finrank ℝ Y : ℝ≥0) * D ^ 2 * (T * V).toNNReal, ?_⟩
  intro ε hε ε' hε' b hb x U U' hU hU'
  have hT : 0 ≤ T := hb.1.le.trans hb.2
  let J := regularizedCovariantHeatKernel p ρ ε b x
  let J' := regularizedCovariantHeatKernel p ρ ε' b x
  obtain ⟨F, hF, hFconv⟩ := hNoise ε (hε₀.trans_le hε.1) b hb x
  obtain ⟨F', hF', hF'conv⟩ := hNoise ε' (hε₀.trans_le hε'.1) b hb x
  have hFae : U =ᵐ[μ] hW.cylindricalVectorIntegral F := by
    filter_upwards [hU, hFconv] with ω h1 h2
    exact tendsto_nhds_unique h1 h2
  have hF'ae : U' =ᵐ[μ] hW.cylindricalVectorIntegral F' := by
    filter_upwards [hU', hF'conv] with ω h1 h2
    exact tendsto_nhds_unique h1 h2
  let M := (D : ℝ) * |ε - ε'|
  have hM (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) b) (y : Torus2) :
      ‖J r y - J' r y‖ ≤ M := hD ε hε ε' hε' b hb r hr x y
  calc
    _ = ∫ ω, ‖hW.cylindricalVectorIntegral F ω - hW.cylindricalVectorIntegral F' ω‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [hFae, hF'ae] with ω h1 h2
      rw [h1, h2]
    _ ≤ (Module.finrank ℝ Y : ℝ) * M ^ 2 * ((b - 0) * V) :=
      hW.integral_sq_norm_sub_vecIntegral_le_of_kernel_diff hb.1.le F F' hF hF' hM
    _ ≤ (Module.finrank ℝ Y : ℝ) * M ^ 2 * (T * V) := by
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb.2 hV) (by positivity)
    _ = _ := by
      push_cast
      rw [Real.coe_toNNReal _ (mul_nonneg hT hV)]
      dsimp only [M]
      ring

/-- The original-Wiener versions of the closed initial scalar noise family
are mean-square Lipschitz on compact positive cutoff intervals. -/
theorem IsCovHeatKernel.exists_integral_sq_norm_regularizedInitialNoise_scale_le
    (hW : IsCylindricalWiener 𝓕 μ W)
    (act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T ε₀ ε₁ : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {p : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hp : IsCovHeatKernel act T B p)
    (hB : ∀ r ∈ Ioc (0 : ℝ) T, ContDiff ℝ 1 (B r ∘ torusProj))
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hε₀ : 0 < ε₀) :
    ∃ C : ℝ≥0, ∀ ε ∈ Icc ε₀ ε₁, ∀ ε' ∈ Icc ε₀ ε₁, ∀ b ∈ Ioc 0 T, ∀ x : Torus2,
      ∀ U U' : Ω → Y,
        (∀ᵐ ω ∂μ, Tendsto
          (fun r => noisePathIntegral (W ω) (regularizedCovariantHeatKernel p ρ ε b x) r b)
          (𝓝[>] 0) (𝓝 (U ω))) →
        (∀ᵐ ω ∂μ, Tendsto
          (fun r => noisePathIntegral (W ω) (regularizedCovariantHeatKernel p ρ ε' b x) r b)
          (𝓝[>] 0) (𝓝 (U' ω))) →
        ∫ ω, ‖U ω - U' ω‖ ^ 2 ∂μ ≤ (C : ℝ) * |ε - ε'| ^ 2 := by
  refine hW.exists_integral_sq_norm_initialNoise_scale_le_of_heat_envelope p hρ hε₀ 1 ?_ ?_
  · intro b hb r hr x y
    simp only [NNReal.coe_one, one_mul]
    exact Proofs.norm_isCovHeatKernel_le_torusHeatKernel_of_skew act hskew hp hr.1 hr.2 hb.2
      (fun s hs => hB s ⟨hr.1.trans hs.1, hs.2.le.trans hb.2⟩) y x
  · exact fun ε hε b hb x =>
      IsCovHeatKernel.exists_ae_regularizedNoise_initial hW act hskew hp hB hρ hε hb.1 hb.2 x

/-- The actual curvature-coupled kernel has one Gaussian envelope
over the positive-time triangle of the initial-class flow. -/
theorem IsInitialClassFlow.exists_norm_isCovHeatKernelCurv_le_uniform
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B) (hκ : κ < 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) :
    ∃ G : ℝ≥0, ∀ r b, 0 < r → r < b → b ≤ T → ∀ y x : Torus2,
      ‖q r y b x‖ ≤ (G : ℝ) * torusHeatKernel (b - r) (x - y) := by
  obtain ⟨C, _, hC⟩ := hI.exists_integral_curvatureSup_le hκ
  let e : ℝ := 1 - (1 + κ) / 2
  let M : ℝ := (C : ℝ) * T ^ e / e
  refine ⟨⟨Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ * M), Real.exp_nonneg _⟩, ?_⟩
  intro r b hr hrb hbT y x
  refine (Proofs.norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel
    S hI.1.2.1 hq hr hrb hbT y x).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
    (torusHeatKernel_pos (sub_pos.2 hrb) _).le
  refine mul_le_mul_of_nonneg_left ((hC r b hr.le hrb.le hbT).trans ?_) (by positivity)
  have he : 0 ≤ e := by dsimp [e]; linarith
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hr.trans hrb).le hbT he) C.coe_nonneg) he

/-- The original-Wiener versions of the initial curvature noise family
are mean-square Lipschitz on compact positive cutoff intervals. -/
theorem IsInitialClassFlow.exists_integral_sq_norm_regularizedInitialCurvatureNoise_scale_le
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
    {w : Ω → ℝ → TestDual (OneFormVal 𝔤)} (hW : IsCylindricalWiener 𝓕 μ w)
    {S : YMHSetting n 𝔤 V} {κ T ε₀ ε₁ : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B) (hκ : κ < 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hε₀ : 0 < ε₀) :
    ∃ C : ℝ≥0, ∀ ε ∈ Icc ε₀ ε₁, ∀ ε' ∈ Icc ε₀ ε₁, ∀ b ∈ Ioc 0 T, ∀ x : Torus2,
      ∀ U U' : Ω → OneFormVal 𝔤,
        (∀ᵐ ω ∂μ, Tendsto
          (fun r => noisePathIntegral (w ω) (regularizedCovariantHeatKernel q ρ ε b x) r b)
          (𝓝[>] 0) (𝓝 (U ω))) →
        (∀ᵐ ω ∂μ, Tendsto
          (fun r => noisePathIntegral (w ω) (regularizedCovariantHeatKernel q ρ ε' b x) r b)
          (𝓝[>] 0) (𝓝 (U' ω))) →
        ∫ ω, ‖U ω - U' ω‖ ^ 2 ∂μ ≤ (C : ℝ) * |ε - ε'| ^ 2 := by
  obtain ⟨G, hG⟩ := hI.exists_norm_isCovHeatKernelCurv_le_uniform hκ hq
  exact hW.exists_integral_sq_norm_initialNoise_scale_le_of_heat_envelope q hρ hε₀ G
    (fun b hb r hr x y => hG r b hr.1 hr.2 hb.2 y x)
    (fun ε hε b hb x => hI.exists_ae_regularizedCurvatureNoise_initial hW hκ hq hρ hε hb.1 hb.2 x)

end YangMillsGlobal

end

end
