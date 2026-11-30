/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.StationaryMehlerRemainderIntegrability

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import YangMillsGlobal.Heat.StationaryMehlerInitialTrace
import YangMillsGlobal.Heat.StationaryMehlerTerminalTrace

/-! # Spatial convolution for the stationary Mehler remainder

The plane Gaussian convolution at unequal positive times supplies the spatial
integration in TeX L5971–5975. -/

public section

open Filter MeasureTheory Set
open scoped ContDiff

namespace YangMillsGlobal

private theorem planeSq_gaussian_complete_square {s b : ℝ}
    (hs : 0 < s) (hsb : s < b) (x z : Fin 2 → ℝ) :
    planeSq z / s + planeSq (x - z) / (b - s) =
      planeSq x / b + (b / (s * (b - s))) * planeSq (z - (s / b) • x) := by
  have hb := hs.trans hsb
  have hgap := sub_pos.mpr hsb
  simp only [planeSq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hs.ne', hb.ne', hgap.ne']
  ring

/-- The product of two plane Gaussians with the same rate convolves exactly
to the Gaussian at the sum of their positive lags. -/
theorem integral_mul_exp_neg_planeSq_over_lags {c s b : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hsb : s < b) (x : Fin 2 → ℝ) :
    (∫ z : Fin 2 → ℝ, Real.exp (-(c * planeSq z / s)) *
      Real.exp (-(c * planeSq (x - z) / (b - s)))) =
      (Real.pi * s * (b - s) / (c * b)) * Real.exp (-(c * planeSq x / b)) := by
  have hb := hs.trans hsb
  have hgap := sub_pos.mpr hsb
  let k := c * b / (s * (b - s))
  have hk : 0 < k := div_pos (mul_pos hc hb) (mul_pos hs hgap)
  have hFac (z : Fin 2 → ℝ) :
      Real.exp (-(c * planeSq z / s)) * Real.exp (-(c * planeSq (x - z) / (b - s))) =
        Real.exp (-(c * planeSq x / b)) * Real.exp (-(k * planeSq (z - (s / b) • x))) := by
    simp only [← Real.exp_add]
    congr 1
    calc
      _ = -c * (planeSq z / s + planeSq (x - z) / (b - s)) := by ring
      _ = _ := by
        rw [planeSq_gaussian_complete_square hs hsb x z]
        dsimp only [k]
        ring
  simp_rw [hFac]
  rw [integral_const_mul]
  have hShift := integral_add_right_eq_self (μ := volume)
    (fun z : Fin 2 → ℝ => Real.exp (-(k * planeSq z))) (-((s / b) • x))
  simp only [← sub_eq_add_neg] at hShift
  rw [hShift, integral_exp_neg_mul_planeSq hk]
  dsimp only [k]
  field_simp [hc.ne', hs.ne', hb.ne', hgap.ne']

/-- A Gaussian bound for the forcing gives a Gaussian bound for its pairing
with the adjoint phased row, after exact spatial integration. -/
theorem norm_integral_inner_adjoint_stationaryMehlerFTheta_le_of_gaussian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {X : E →ₗ[ℝ] E} (hX : ∀ u v : E, inner ℝ (X u) v = -inner ℝ u (X v))
    {c s b M : ℝ} (hc : 0 < c) (hc₄ : c ≤ 1 / 4) (hs : 0 < s) (hsb : s < b)
    (hM : 0 ≤ M) (x : Fin 2 → ℝ) (w : OneFormVal E)
    {g : (Fin 2 → ℝ) → OneFormVal E}
    (hg : ∀ z, ‖g z‖ ≤ (M / s) * Real.exp (-(c * planeSq z / s))) :
    ‖∫ z, inner ℝ (g z) ((stationaryMehlerFTheta X hX s z b x).adjoint w)‖ ≤
      (Real.exp (2 * ‖X.toContinuousLinearMap‖ * b) / (4 * c * b) *
        Real.exp (-(c * planeSq x / b))) * ‖w‖ * M := by
  have hb := hs.trans hsb
  have hgap := sub_pos.mpr hsb
  let A := ‖X.toContinuousLinearMap‖
  let D := (M / s) * (Real.exp (2 * A * b) / (4 * Real.pi * (b - s))) * ‖w‖
  let p (z : Fin 2 → ℝ) := Real.exp (-(c * planeSq z / s))
  let q (z : Fin 2 → ℝ) := Real.exp (-(c * planeSq (x - z) / (b - s)))
  have hp : Integrable p := by
    have hp' := integrable_exp_neg_mul_planeSq (div_pos hc hs)
    refine hp'.congr (ae_of_all _ fun z => ?_)
    dsimp only [p]
    congr 1
    ring
  have hq (z : Fin 2 → ℝ) : 0 ≤ q z ∧ q z ≤ 1 := by
    refine ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr ?_⟩
    exact neg_nonpos.mpr (div_nonneg (mul_nonneg hc.le (by unfold planeSq; positivity)) hgap.le)
  have hpq : Integrable (fun z => p z * q z) := by
    apply hp.mono'
    · have hp' : Continuous p :=
        Real.continuous_exp.comp ((continuous_planeSq.const_mul c).div_const s).neg
      have hsq : Continuous (fun z => planeSq (x - z)) :=
        continuous_planeSq.comp (continuous_const.sub continuous_id)
      have hq' : Continuous q :=
        Real.continuous_exp.comp ((hsq.const_mul c).div_const (b - s)).neg
      exact (hp'.mul hq').aestronglyMeasurable
    · exact ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hq z).1)]
        exact mul_le_of_le_one_right (Real.exp_nonneg _) (hq z).2
  have hRow (z : Fin 2 → ℝ) :
      ‖(stationaryMehlerFTheta X hX s z b x).adjoint w‖ ≤
        (Real.exp (2 * A * b) / (4 * Real.pi * (b - s))) * q z * ‖w‖ := by
    have hExp : Real.exp (2 * A * (b - s)) ≤ Real.exp (2 * A * b) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_self _ hs.le)
        (mul_nonneg zero_le_two (norm_nonneg _)))
    have hsquare : planeSq (x - z) = planeSq (z - x) := by
      simp only [planeSq, Pi.sub_apply]
      ring
    have hGe : Real.exp (-(1 / (4 * (b - s)) * planeSq (z - x))) ≤ q z := by
      apply Real.exp_le_exp.mpr
      apply neg_le_neg
      rw [hsquare]
      calc
        c * planeSq (z - x) / (b - s) = c * (planeSq (z - x) / (b - s)) := by ring
        _ ≤ (1 / 4) * (planeSq (z - x) / (b - s)) :=
          mul_le_mul_of_nonneg_right hc₄
            (div_nonneg (by unfold planeSq; positivity) hgap.le)
        _ = _ := by field_simp [hgap.ne']
    rw [adjoint_stationaryMehlerFTheta]
    refine (norm_stationaryMehlerFTheta_apply_le hX hsb x z w (norm_nonneg _)
      (fun u => X.toContinuousLinearMap.le_opNorm u)).trans ?_
    rw [mehlerKernel_zero]
    calc
      _ ≤ Real.exp (2 * A * b) * (1 / (4 * Real.pi * (b - s)) * q z) * ‖w‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg w)
        exact mul_le_mul hExp (mul_le_mul_of_nonneg_left hGe (by positivity))
          (by positivity) (Real.exp_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ ∫ z, D * (p z * q z) := by
      apply norm_integral_le_of_norm_le (hpq.const_mul _)
      exact ae_of_all _ fun z => calc
        ‖inner ℝ (g z) ((stationaryMehlerFTheta X hX s z b x).adjoint w)‖ ≤
            ‖g z‖ * ‖(stationaryMehlerFTheta X hX s z b x).adjoint w‖ :=
          norm_inner_le_norm _ _
        _ ≤ (M / s * p z) *
            ((Real.exp (2 * A * b) / (4 * Real.pi * (b - s))) * q z * ‖w‖) :=
          mul_le_mul (hg z) (hRow z) (norm_nonneg _) (by positivity)
        _ = _ := by dsimp only [D]; ring
    _ = _ := by
      rw [integral_const_mul, integral_mul_exp_neg_planeSq_over_lags hc hs hsb x]
      dsimp only [D, A]
      field_simp [hs.ne', hgap.ne', hc.ne', hb.ne', Real.pi_ne_zero]

/-- The spatial convolution cancels both inverse lags in the forcing pairing.
Only the given scalar time profile remains under the time integral. -/
theorem intervalIntegrable_and_norm_intervalIntegral_inner_adjoint_stationaryMehlerFTheta_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {X : E →ₗ[ℝ] E} (hX : ∀ u v : E, inner ℝ (X u) v = -inner ℝ u (X v))
    {c b : ℝ} (hc : 0 < c) (hc₄ : c ≤ 1 / 4) (hb : 0 < b)
    {m : ℝ → ℝ} (hm : IntervalIntegrable m volume 0 b) (hm₀ : ∀ s ∈ Ioo 0 b, 0 ≤ m s)
    (x : Fin 2 → ℝ) (w : OneFormVal E)
    {g : ℝ → (Fin 2 → ℝ) → OneFormVal E} {K : Set (Fin 2 → ℝ)} (hK : IsCompact K)
    (hg : ContinuousOn (Function.uncurry g) (Ioo 0 b ×ˢ univ))
    (hg₀ : ∀ s ∈ Ioo 0 b, ∀ z ∉ K, g s z = 0)
    (hgG : ∀ s ∈ Ioo 0 b, ∀ z,
      ‖g s z‖ ≤ m s / s * Real.exp (-(c * planeSq z / s))) :
    let F (s : ℝ) := ∫ z, inner ℝ (g s z) ((stationaryMehlerFTheta X hX s z b x).adjoint w)
    IntervalIntegrable F volume 0 b ∧ ‖∫ s in (0 : ℝ)..b, F s‖ ≤
      (Real.exp (2 * ‖X.toContinuousLinearMap‖ * b) / (4 * c * b) *
        Real.exp (-(c * planeSq x / b))) * ‖w‖ * (∫ s in (0 : ℝ)..b, m s) := by
  intro F
  let L := (Real.exp (2 * ‖X.toContinuousLinearMap‖ * b) / (4 * c * b) *
    Real.exp (-(c * planeSq x / b))) * ‖w‖
  let v (s : ℝ) (z : Fin 2 → ℝ) := (stationaryMehlerFTheta X hX s z b x).adjoint w
  have hV : ContinuousOn (Function.uncurry v) (Ioo 0 b ×ˢ univ) :=
    (contDiffOn_adjoint_stationaryMehlerFTheta_column hX b x w).continuousOn.mono
      (prod_mono Ioo_subset_Iio_self Subset.rfl)
  have hF : ContinuousOn F (Ioo 0 b) :=
    continuousOn_integral_of_compact_support hK (hg.inner hV) (fun s z hs hz => by
      rw [hg₀ s hs z hz, inner_zero_left])
  have hBound (s : ℝ) (hs : s ∈ Ioo 0 b) : ‖F s‖ ≤ L * m s :=
    norm_integral_inner_adjoint_stationaryMehlerFTheta_le_of_gaussian hX hc hc₄
      hs.1 hs.2 (hm₀ s hs) x w (hgG s hs)
  have hInt : IntervalIntegrable F volume 0 b := by
    refine (hm.const_mul L).mono_fun' ?_ ?_
    · rw [uIoc_of_le hb.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact hF.aestronglyMeasurable measurableSet_Ioo
    · rw [uIoc_of_le hb.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact hBound s hs
  refine ⟨hInt, ?_⟩
  calc
    ‖∫ s in (0 : ℝ)..b, F s‖ ≤ ∫ s in (0 : ℝ)..b, ‖F s‖ :=
      intervalIntegral.norm_integral_le_integral_norm hb.le
    _ ≤ ∫ s in (0 : ℝ)..b, L * m s :=
      intervalIntegral.integral_mono_on_of_le_Ioo hb.le hInt.norm (hm.const_mul L) hBound
    _ = L * (∫ s in (0 : ℝ)..b, m s) := intervalIntegral.integral_const_mul L m

/-- Internal bound for the actual localized remainder in terms of an
integrable scalar profile dominating its forcing in TeX L5969–5975. -/
theorem norm_localizedMehlerTimeZeroRemainderSkew_le_of_gaussian_residual
    {n : ℕ} {𝔤 V E : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (y : Fin 2 → ℝ) (e : OneFormVal E)
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
    (hψ0 : ψ 0 = 1) (hχ : ContDiff ℝ 2 χ)
    (hχs : tsupport χ ⊆ Metric.closedBall 0 (1 / 10)) (hχ0 : χ 0 = 1)
    {c b : ℝ} (hc : 0 < c) (hc₄ : c ≤ 1 / 4) (hb : b ∈ Ioo 0 T)
    {m : ℝ → ℝ} (hm : IntervalIntegrable m volume 0 b) (hm₀ : ∀ s ∈ Ioo 0 b, 0 ≤ m s)
    (x : Fin 2 → ℝ) :
    let u := localizedMehlerTimeZeroRemainderSkew S act hskew hB q y e ψ χ
    let X := act (curvature S (B 0) (torusProj y) 0 1)
    let g (s : ℝ) (z : Fin 2 → ℝ) :=
      deriv (fun r => u r z) s - stationaryPhasedOpV X (u s) z
    (∀ s ∈ Ioo 0 b, ∀ z, ‖g s z‖ ≤ m s / s * Real.exp (-(c * planeSq z / s))) →
      ‖u b x‖ ≤ (Real.exp (2 * ‖X.toContinuousLinearMap‖ * b) / (4 * c * b) *
        Real.exp (-(c * planeSq x / b))) * (∫ s in (0 : ℝ)..b, m s) := by
  intro u X g hgG
  obtain ⟨hG, hZero⟩ :=
    continuousOn_and_eq_zero_localizedMehlerTimeZeroResidualSkew S act hskew hB hq y e
      hψ hρ hψρ hχ
  let v := u b x
  let X₀ := curvature S (B 0) (torusProj y) 0 1
  let L := Real.exp (2 * ‖X.toContinuousLinearMap‖ * b) / (4 * c * b) *
    Real.exp (-(c * planeSq x / b))
  have hSub : Ioo 0 b ⊆ Ioo 0 T := fun _ hs => ⟨hs.1, hs.2.trans hb.2⟩
  have hg : ContinuousOn (Function.uncurry g) (Ioo 0 b ×ˢ univ) :=
    hG.mono (prod_mono hSub Subset.rfl)
  have hg₀ (s : ℝ) (hs : s ∈ Ioo 0 b) (z : Fin 2 → ℝ)
      (hz : z ∉ Metric.closedBall (0 : Fin 2 → ℝ) (1 / 10)) : g s z = 0 :=
    hZero s (hSub hs) z (fun hz' => hz (hχs hz'))
  obtain ⟨hInt, hBd⟩ :=
    intervalIntegrable_and_norm_intervalIntegral_inner_adjoint_stationaryMehlerFTheta_le
      (hskew X₀) hc hc₄ hb.1 hm hm₀ x v (isCompact_closedBall _ _) hg hg₀ hgG
  have hRep := inner_localizedMehlerTimeZeroRemainderSkew_eq_intervalIntegral
    S act hskew hB hq y e hψ hρ hψρ hχ hχs hψ0 hχ0 hb x v hInt
  change ‖v‖ ≤ L * (∫ s in (0 : ℝ)..b, m s)
  by_cases hv : ‖v‖ = 0
  · rw [hv]
    have hmInt : 0 ≤ ∫ s in (0 : ℝ)..b, m s := by
      simpa only [intervalIntegral.integral_zero] using
        intervalIntegral.integral_mono_on_of_le_Ioo hb.1.le intervalIntegrable_const hm hm₀
    have hL : 0 ≤ L := mul_nonneg
      (div_nonneg (Real.exp_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hc.le) hb.1.le))
      (Real.exp_nonneg _)
    exact mul_nonneg hL hmInt
  · have hv' := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
    apply le_of_mul_le_mul_right _ hv'
    have hBd' : ‖inner ℝ v v‖ ≤ L * ‖v‖ * (∫ s in (0 : ℝ)..b, m s) := by
      rw [hRep]
      exact hBd
    rw [real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _), pow_two] at hBd'
    exact hBd'.trans_eq (by ring)

/-- Internal bound for the actual localized remainder for the adjoint action. -/
theorem norm_localizedMehlerTimeZeroRemainder_le_of_gaussian_residual
    {n : ℕ} {𝔤 V : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (S : YMHSetting n 𝔤 V) {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (y : Fin 2 → ℝ) (e : OneFormVal 𝔤)
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
    (hψ0 : ψ 0 = 1) (hχ : ContDiff ℝ 2 χ)
    (hχs : tsupport χ ⊆ Metric.closedBall 0 (1 / 10)) (hχ0 : χ 0 = 1)
    {c b : ℝ} (hc : 0 < c) (hc₄ : c ≤ 1 / 4) (hb : b ∈ Ioo 0 T)
    {m : ℝ → ℝ} (hm : IntervalIntegrable m volume 0 b) (hm₀ : ∀ s ∈ Ioo 0 b, 0 ≤ m s)
    (x : Fin 2 → ℝ) :
    let u := localizedMehlerTimeZeroRemainder S hB q y e ψ χ
    let X := S.bracket (curvature S (B 0) (torusProj y) 0 1)
    let g (s : ℝ) (z : Fin 2 → ℝ) :=
      deriv (fun r => u r z) s - stationaryPhasedOpV X (u s) z
    (∀ s ∈ Ioo 0 b, ∀ z, ‖g s z‖ ≤ m s / s * Real.exp (-(c * planeSq z / s))) →
      ‖u b x‖ ≤ (Real.exp (2 * ‖X.toContinuousLinearMap‖ * b) / (4 * c * b) *
        Real.exp (-(c * planeSq x / b))) * (∫ s in (0 : ℝ)..b, m s) := by
  exact norm_localizedMehlerTimeZeroRemainderSkew_le_of_gaussian_residual
    S S.bracket S.inner_bracket_left hB hq y e hψ hρ hψρ hψ0 hχ hχs hχ0
    hc hc₄ hb hm hm₀ x

end YangMillsGlobal

end
