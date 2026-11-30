/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.ActualRayCurvatureVariation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Abel
import YangMillsGlobal.Heat.ActualRayCurvatureTrace
import YangMillsGlobal.Heat.TransportInverse

/-! # Norm bounds for the actual ray-curvature integral (L5035–5039) -/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem norm_transportAlongRay_le_one
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T lag r : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) (Icc s T ×ˢ univ))
    (y δ : Fin 2 → ℝ) (hlag : lag ∈ Icc 0 (T - s)) (hr : r ∈ Icc (0 : ℝ) 1) :
    ‖transportAlongRay act hSkew hB y lag δ r‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    rw [norm_transportAlongRay_apply act hSkew hB y δ hlag hr u, one_mul]

private theorem norm_adjoint_comp_comp_transportAlongRay_le
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T lag r : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) (Icc s T ×ˢ univ))
    (y δ : Fin 2 → ℝ) (hlag : lag ∈ Icc 0 (T - s)) (hr : r ∈ Icc (0 : ℝ) 1)
    (X : E →L[ℝ] E) :
    let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
    ‖(transportAlongRay act hSkew hB y lag δ r).adjoint.comp
        (X.comp (transportAlongRay act hSkew hB y lag δ r))‖ ≤ ‖X‖ := by
  intro _
  set P := transportAlongRay act hSkew hB y lag δ r
  have hP : ‖P‖ ≤ 1 := norm_transportAlongRay_le_one act hSkew hB y δ hlag hr
  have hPa : ‖P.adjoint‖ ≤ 1 := by rw [LinearIsometryEquiv.norm_map]; exact hP
  calc ‖P.adjoint.comp (X.comp P)‖ ≤ ‖P.adjoint‖ * (‖X‖ * ‖P‖) :=
        (P.adjoint.opNorm_comp_le _).trans
          (mul_le_mul_of_nonneg_left (X.opNorm_comp_le P) (norm_nonneg _))
    _ ≤ 1 * (‖X‖ * 1) :=
        mul_le_mul hPa (mul_le_mul_of_nonneg_left hP (norm_nonneg _)) (by positivity)
          zero_le_one
    _ = ‖X‖ := by ring

/-- Internal form of the first inequality in eq:covd-parallel-transport-intermediate
(L5037) with an explicit integrable majorant of the contraction
`lag ∂ₜB_j + δⁱ F_ij` along the ray. -/
private theorem norm_actualRayCurvatureIntegral_le_of_coefficient_le_lagWalls
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ))
    (y : Fin 2 → ℝ) {lag : ℝ} (hlag : lag ∈ Ioc 0 (T - s)) (j : Fin 2) (δ : Fin 2 → ℝ)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1)
    (hcoef : ∀ r ∈ Ioo (0 : ℝ) 1,
      ‖lag • deriv (fun r' => B r' (torusProj (y + r • δ))) (s + r * lag) j
        + ∑ i, δ i • curvature S (B (s + r * lag)) (torusProj (y + r • δ)) i j‖ ≤ g r) :
    ‖actualRayCurvatureIntegral act S.bracket.toContinuousBilinearMap hSkew hB.continuousOn
        y lag j δ‖ ≤ ‖act.toContinuousBilinearMap‖ * ∫ r in (0 : ℝ)..1, r * g r := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hlag' : lag ∈ Icc 0 (T - s) := Ioc_subset_Icc_self hlag
  rw [actualRayCurvatureIntegral_eq_integral_time_add_curvature_lagWalls S act hSkew hB y hlag j δ,
    ← intervalIntegral.integral_const_mul]
  have hrg : IntervalIntegrable (fun r => r * g r) volume 0 1 := by
    simpa only [Pi.mul_apply, id_eq, mul_comm] using hg.continuousOn_mul continuousOn_id
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ (hrg.const_mul _)
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (1 : ℝ))] with r hr₁ hr
  have hr_ne : r ≠ 1 := by simpa only [mem_compl_iff, mem_singleton_iff] using hr₁
  have hr' : r ∈ Ioo (0 : ℝ) 1 := ⟨hr.1, lt_of_le_of_ne hr.2 hr_ne⟩
  dsimp only
  rw [norm_smul, Real.norm_of_nonneg hr.1.le]
  calc r * ‖_‖ ≤ r * ‖act.toContinuousBilinearMap
          (lag • deriv (fun r' => B r' (torusProj (y + r • δ))) (s + r * lag) j
            + ∑ i, δ i • curvature S (B (s + r * lag)) (torusProj (y + r • δ)) i j)‖ :=
        mul_le_mul_of_nonneg_left (norm_adjoint_comp_comp_transportAlongRay_le act hSkew
          hB.continuousOn y δ hlag' (Ioc_subset_Icc_self hr) _) hr.1.le
    _ ≤ r * (‖act.toContinuousBilinearMap‖ * g r) :=
        mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left (hcoef r hr') (norm_nonneg _))) hr.1.le
    _ = ‖act.toContinuousBilinearMap‖ * (r * g r) := by ring

/-- Internal form of the first inequality in eq:covd-parallel-transport-intermediate
(L5037) with an explicit integrable majorant of the contraction
`lag ∂ₜB_j + δⁱ F_ij` along the ray. -/
theorem norm_actualRayCurvatureIntegral_le_of_coefficient_le
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ))
    (y : Fin 2 → ℝ) {lag : ℝ} (hlag : lag ∈ Ioo 0 (T - s)) (j : Fin 2) (δ : Fin 2 → ℝ)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1)
    (hcoef : ∀ r ∈ Ioc (0 : ℝ) 1,
      ‖lag • deriv (fun r' => B r' (torusProj (y + r • δ))) (s + r * lag) j
        + ∑ i, δ i • curvature S (B (s + r * lag)) (torusProj (y + r • δ)) i j‖ ≤ g r) :
    ‖actualRayCurvatureIntegral act S.bracket.toContinuousBilinearMap hSkew hB.continuousOn
        y lag j δ‖ ≤ ‖act.toContinuousBilinearMap‖ * ∫ r in (0 : ℝ)..1, r * g r :=
  norm_actualRayCurvatureIntegral_le_of_coefficient_le_lagWalls S act hSkew hB y
    (Ioo_subset_Ioc_self hlag) j δ hg (fun r hr => hcoef r (Ioo_subset_Ioc_self hr))

/-- Bound a covariant spatial derivative of the actual localized transported field
by an integrable majorant of the ray curvature contraction. -/
private theorem norm_covD_localizedRayTransportField_le_of_coefficient_le_lagWalls
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ))
    (y : Fin 2 → ℝ) {lag : ℝ} (hlag : lag ∈ Ioc 0 (T - s)) (j : Fin 2) (e : E)
    {ψ : (Fin 2 → ℝ) → ℝ} {δ : Fin 2 → ℝ}
    (hδ : ∀ i, |δ i| < Real.pi) (hψ : ∀ᶠ z in 𝓝 δ, ψ z = 1)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1)
    (hcoef : ∀ r ∈ Ioo (0 : ℝ) 1,
      ‖lag • deriv (fun r' => B r' (torusProj (y + r • δ))) (s + r * lag) j
        + ∑ i, δ i • curvature S (B (s + r * lag)) (torusProj (y + r • δ)) i j‖ ≤ g r) :
    ‖covD act (B (s + lag)) j (localizedRayTransportField act hSkew hB.continuousOn ψ y lag e)
        (torusProj (y + δ))‖ ≤
      ‖act.toContinuousBilinearMap‖ * (∫ r in (0 : ℝ)..1, r * g r) * ‖e‖ := by
  have hsT : s < T := sub_pos.mp (hlag.1.trans_le hlag.2)
  have h := (covD_localizedRayTransportField_eventuallyEq_curvatureIntegral act
    S.bracket.toContinuousBilinearMap hSkew hBracket hB y hsT (Ioc_subset_Icc_self hlag)
    j e hδ hψ).self_of_nhds
  simp only [add_sub_cancel_left] at h
  rw [h, norm_transportAlongRay_apply act hSkew hB.continuousOn y δ
    (Ioc_subset_Icc_self hlag) ⟨zero_le_one, le_rfl⟩]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    (norm_actualRayCurvatureIntegral_le_of_coefficient_le_lagWalls S act hSkew hB y hlag j δ hg
      hcoef)
    (norm_nonneg _))

/-- Bound a covariant spatial derivative of the actual localized transported field
by an integrable majorant of the ray curvature contraction. -/
theorem norm_covD_localizedRayTransportField_le_of_coefficient_le
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ))
    (y : Fin 2 → ℝ) {lag : ℝ} (hlag : lag ∈ Ioo 0 (T - s)) (j : Fin 2) (e : E)
    {ψ : (Fin 2 → ℝ) → ℝ} {δ : Fin 2 → ℝ}
    (hδ : ∀ i, |δ i| < Real.pi) (hψ : ∀ᶠ z in 𝓝 δ, ψ z = 1)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1)
    (hcoef : ∀ r ∈ Ioc (0 : ℝ) 1,
      ‖lag • deriv (fun r' => B r' (torusProj (y + r • δ))) (s + r * lag) j
        + ∑ i, δ i • curvature S (B (s + r * lag)) (torusProj (y + r • δ)) i j‖ ≤ g r) :
    ‖covD act (B (s + lag)) j (localizedRayTransportField act hSkew hB.continuousOn ψ y lag e)
        (torusProj (y + δ))‖ ≤
      ‖act.toContinuousBilinearMap‖ * (∫ r in (0 : ℝ)..1, r * g r) * ‖e‖ :=
  norm_covD_localizedRayTransportField_le_of_coefficient_le_lagWalls S act hSkew hBracket hB y
    (Ioo_subset_Ioc_self hlag) j e hδ hψ hg (fun r hr => hcoef r (Ioo_subset_Ioc_self hr))

private theorem intervalIntegrable_ray_affine {f : ℝ → ℝ} {s lag : ℝ} (hlag : 0 < lag)
    (hf : IntervalIntegrable f volume s (s + lag)) :
    IntervalIntegrable (fun r => f (s + r * lag)) volume 0 1 := by
  simpa only [sub_self, add_sub_cancel_left, zero_div, div_self hlag.ne'] using
    (hf.comp_add_left s).comp_mul_right (c := lag)

private theorem integral_ray_affine (f : ℝ → ℝ) {s lag : ℝ} (hlag : 0 < lag) :
    (∫ r in (0 : ℝ)..1, f (s + r * lag)) = lag⁻¹ * ∫ x in s..(s + lag), f x := by
  simpa [mul_comm, add_comm] using
    (intervalIntegral.integral_comp_mul_add (a := 0) (b := 1) f hlag.ne' s)

private theorem integral_ray_normalization_le
    {a f : ℝ → ℝ} {s lag d : ℝ} (hlag : 0 < lag) (hd : 0 ≤ d)
    (ha0 : ∀ x ∈ Icc s (s + lag), 0 ≤ a x) (hf0 : ∀ x ∈ Icc s (s + lag), 0 ≤ f x)
    (ha : IntervalIntegrable a volume s (s + lag))
    (hf : IntervalIntegrable f volume s (s + lag))
    (hf₂ : IntervalIntegrable (fun x => f x ^ 2) volume s (s + lag)) :
    (∫ r in (0 : ℝ)..1, r * (lag * a (s + r * lag) + d * f (s + r * lag))) ≤
      (∫ x in s..(s + lag), a x) +
        (d / Real.sqrt (3 * lag)) * Real.sqrt (∫ x in s..(s + lag), f x ^ 2) := by
  let A (r : ℝ) := lag * a (s + r * lag)
  let F (r : ℝ) := f (s + r * lag)
  have hslab (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : s + r * lag ∈ Icc s (s + lag) := by
    exact ⟨le_add_of_nonneg_right (mul_nonneg hr.1 hlag.le),
      add_le_add_right (by simpa using mul_le_mul_of_nonneg_right hr.2 hlag.le) s⟩
  have hAi : IntervalIntegrable A volume 0 1 :=
    (intervalIntegrable_ray_affine hlag ha).const_mul lag
  have hFi : IntervalIntegrable F volume 0 1 := intervalIntegrable_ray_affine hlag hf
  have hFi₂ : IntervalIntegrable (fun r => F r ^ 2) volume 0 1 :=
    intervalIntegrable_ray_affine hlag hf₂
  have hAiw : IntervalIntegrable (fun r => r * A r) volume 0 1 := by
    simpa only [Pi.mul_apply, id_eq, mul_comm] using hAi.continuousOn_mul continuousOn_id
  have hFiw : IntervalIntegrable (fun r => r * F r) volume 0 1 := by
    simpa only [Pi.mul_apply, id_eq, mul_comm] using hFi.continuousOn_mul continuousOn_id
  have hA : (∫ r in (0 : ℝ)..1, r * A r) ≤ ∫ x in s..(s + lag), a x := by
    calc
      _ ≤ ∫ r in (0 : ℝ)..1, A r :=
        intervalIntegral.integral_mono_on zero_le_one hAiw hAi fun r hr => by
          have hpos : 0 ≤ A r := mul_nonneg hlag.le (ha0 _ (hslab r hr))
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hr.2 hpos
      _ = _ := by
        simp only [A, intervalIntegral.integral_const_mul, integral_ray_affine a hlag]
        rw [← mul_assoc, mul_inv_cancel₀ hlag.ne', one_mul]
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  have hFiLp : MemLp F (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
    exact (memLp_two_iff_integrable_sq hFi.1.aestronglyMeasurable).2 hFi₂.1
  have hrLp : MemLp (fun r : ℝ => r) (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
    exact (memLp_two_iff_integrable_sq continuous_id.aestronglyMeasurable).2
      ((continuous_id.pow 2).intervalIntegrable 0 1).1
  have hF : (∫ r in (0 : ℝ)..1, r * F r) ≤
      Real.sqrt (∫ x in s..(s + lag), f x ^ 2) / Real.sqrt (3 * lag) := by
    have hn (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) : 0 ≤ F r :=
      hf0 _ (hslab r (Ioc_subset_Icc_self hr))
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => hr.1.le)
      (ae_restrict_of_forall_mem measurableSet_Ioc hn) hrLp hFiLp
    have hcs' : (∫ r in (0 : ℝ)..1, r * F r) ≤
        Real.sqrt (∫ r in (0 : ℝ)..1, r ^ 2) * Real.sqrt (∫ r in (0 : ℝ)..1, F r ^ 2) := by
      simpa only [μ, intervalIntegral.integral_of_le zero_le_one, Real.rpow_two,
        ← Real.sqrt_eq_rpow] using hcs
    refine hcs'.trans_eq ?_
    have hUnit : (∫ r in (0 : ℝ)..1, r ^ 2) = 1 / 3 := by norm_num [integral_pow]
    have hSq : 0 ≤ ∫ x in s..(s + lag), f x ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
    rw [hUnit, show (∫ r in (0 : ℝ)..1, F r ^ 2) =
      lag⁻¹ * ∫ x in s..(s + lag), f x ^ 2 from
        integral_ray_affine (fun x => f x ^ 2) (s := s) hlag]
    rw [← Real.sqrt_mul (by norm_num), show (1 / 3 : ℝ) *
      (lag⁻¹ * ∫ x in s..(s + lag), f x ^ 2) =
        (∫ x in s..(s + lag), f x ^ 2) / (3 * lag) by field_simp [hlag.ne'],
      Real.sqrt_div hSq]
  have hSplit : (fun r : ℝ => r * (lag * a (s + r * lag) + d * f (s + r * lag))) =
      fun r => r * A r + d * (r * F r) := by
    funext r
    dsimp only [A, F]
    ring
  rw [hSplit, intervalIntegral.integral_add hAiw (hFiw.const_mul d),
    intervalIntegral.integral_const_mul]
  calc
    _ ≤ _ := add_le_add hA (mul_le_mul_of_nonneg_left hF hd)
    _ = _ := by ring

private theorem ray_time_mem_Ioc {s lag r : ℝ} (hlag : 0 < lag) (hr : r ∈ Ioc (0 : ℝ) 1) :
    s + r * lag ∈ Ioc s (s + lag) :=
  ⟨lt_add_of_pos_right _ (mul_pos hr.1 hlag),
    add_le_add_right (by simpa using mul_le_mul_of_nonneg_right hr.2 hlag.le) s⟩

/-- Pointwise majorant of the ray contraction `lag ∂ₜB_j + δⁱ F_ij` (L5037). -/
private theorem norm_rayCoefficient_le_time_curvature_of_bounds
    (S : YMHSetting n 𝔤 V) {B : ℝ → Torus2 → OneFormVal 𝔤} {s lag : ℝ} (hlag : 0 < lag)
    (y δ : Fin 2 → ℝ) (j : Fin 2) {a f : ℝ → ℝ} {r : ℝ}
    (hTime : ‖deriv (fun r' => B r' (torusProj (y + r • δ))) (s + r * lag) j‖ ≤ a (s + r * lag))
    (hCurv : ∀ i, ‖curvature S (B (s + r * lag)) (torusProj (y + r • δ)) i j‖ ≤ f (s + r * lag)) :
    ‖lag • deriv (fun r' => B r' (torusProj (y + r • δ))) (s + r * lag) j
        + ∑ i, δ i • curvature S (B (s + r * lag)) (torusProj (y + r • δ)) i j‖ ≤
      lag * a (s + r * lag) + (∑ i : Fin 2, |δ i|) * f (s + r * lag) := by
  have htB : ‖lag • deriv (fun r' => B r' (torusProj (y + r • δ))) (s + r * lag) j‖ ≤
      lag * a (s + r * lag) := by
    rw [norm_smul, Real.norm_of_nonneg hlag.le]
    exact mul_le_mul_of_nonneg_left hTime hlag.le
  have hF : ‖∑ i : Fin 2, δ i • curvature S (B (s + r * lag)) (torusProj (y + r • δ)) i j‖ ≤
      (∑ i : Fin 2, |δ i|) * f (s + r * lag) := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hCurv i) (abs_nonneg _)
  exact (norm_add_le _ _).trans (add_le_add htB hF)

/-- Pointwise majorant of the ray contraction `lag ∂ₜB_j + δⁱ F_ij` (L5037). -/
private theorem norm_rayCoefficient_le_time_curvature
    (S : YMHSetting n 𝔤 V) {B : ℝ → Torus2 → OneFormVal 𝔤} {s lag : ℝ} (hlag : 0 < lag)
    (y δ : Fin 2 → ℝ) (j : Fin 2) {a f : ℝ → ℝ}
    (hTime : ∀ t ∈ Ioc s (s + lag), ∀ x, ‖deriv (fun r => B r x) t j‖ ≤ a t)
    (hCurv : ∀ t ∈ Ioc s (s + lag), ∀ x i, ‖curvature S (B t) x i j‖ ≤ f t)
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    ‖lag • deriv (fun r' => B r' (torusProj (y + r • δ))) (s + r * lag) j
        + ∑ i, δ i • curvature S (B (s + r * lag)) (torusProj (y + r • δ)) i j‖ ≤
      lag * a (s + r * lag) + (∑ i : Fin 2, |δ i|) * f (s + r * lag) := by
  have ht := ray_time_mem_Ioc (s := s) hlag hr
  exact norm_rayCoefficient_le_time_curvature_of_bounds S hlag y δ j
    (hTime _ ht _) (hCurv _ ht _)

private theorem integral_ray_majorant {a f : ℝ → ℝ} {s lag : ℝ} (d : ℝ) (hlag : 0 < lag)
    (ha : IntervalIntegrable a volume s (s + lag))
    (hf : IntervalIntegrable f volume s (s + lag)) :
    (∫ r in (0 : ℝ)..1, (lag * a (s + r * lag) + d * f (s + r * lag))) =
      (∫ t in s..(s + lag), a t) + d * lag⁻¹ * ∫ t in s..(s + lag), f t := by
  rw [intervalIntegral.integral_add ((intervalIntegrable_ray_affine hlag ha).const_mul lag)
      ((intervalIntegrable_ray_affine hlag hf).const_mul d),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_ray_affine a hlag, integral_ray_affine f hlag, mul_inv_cancel_left₀ hlag.ne']
  ring

/-- The first spatial transport derivative estimate from L5037–5039. Spatial
majorants of the time derivative and curvature enter through their L¹ and L²
time integrals on the actual ray, including the terminal time. -/
theorem norm_covD_localizedRayTransportField_le_time_curvature_majorants_lagWalls
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ))
    (y : Fin 2 → ℝ) {lag : ℝ} (hlag : lag ∈ Ioc 0 (T - s)) (j : Fin 2) (e : E)
    {ψ : (Fin 2 → ℝ) → ℝ} {δ : Fin 2 → ℝ}
    (hδ : ∀ i, |δ i| < Real.pi) (hψ : ∀ᶠ z in 𝓝 δ, ψ z = 1)
    {a f : ℝ → ℝ}
    (ha0 : ∀ t ∈ Icc s (s + lag), 0 ≤ a t) (hf0 : ∀ t ∈ Icc s (s + lag), 0 ≤ f t)
    (ha : IntervalIntegrable a volume s (s + lag))
    (hf : IntervalIntegrable f volume s (s + lag))
    (hf₂ : IntervalIntegrable (fun t => f t ^ 2) volume s (s + lag))
    (hTime : ∀ t ∈ Ioo s (s + lag), ∀ x, ‖deriv (fun r => B r x) t j‖ ≤ a t)
    (hCurv : ∀ t ∈ Ioo s (s + lag), ∀ x i, ‖curvature S (B t) x i j‖ ≤ f t) :
    ‖covD act (B (s + lag)) j (localizedRayTransportField act hSkew hB.continuousOn ψ y lag e)
        (torusProj (y + δ))‖ ≤
      ‖act.toContinuousBilinearMap‖ *
        ((∫ t in s..(s + lag), a t) +
          ((∑ i : Fin 2, |δ i|) / Real.sqrt (3 * lag)) *
            Real.sqrt (∫ t in s..(s + lag), f t ^ 2)) * ‖e‖ := by
  let d := ∑ i : Fin 2, |δ i|
  have hd : 0 ≤ d := Finset.sum_nonneg fun i _ => abs_nonneg (δ i)
  let g (r : ℝ) := lag * a (s + r * lag) + d * f (s + r * lag)
  have hg : IntervalIntegrable g volume 0 1 :=
    ((intervalIntegrable_ray_affine hlag.1 ha).const_mul lag).add
      ((intervalIntegrable_ray_affine hlag.1 hf).const_mul d)
  have hcoef (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      ‖lag • deriv (fun r' => B r' (torusProj (y + r • δ))) (s + r * lag) j
        + ∑ i, δ i • curvature S (B (s + r * lag)) (torusProj (y + r • δ)) i j‖ ≤ g r := by
    have hLower := mul_pos hr.1 hlag.1
    have hUpper : r * lag < lag := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hr.2 hlag.1
    have ht : s + r * lag ∈ Ioo s (s + lag) := ⟨by linarith, by linarith⟩
    exact norm_rayCoefficient_le_time_curvature_of_bounds S hlag.1 y δ j (hTime _ ht _)
      (hCurv _ ht _)
  refine (norm_covD_localizedRayTransportField_le_of_coefficient_le_lagWalls
    S act hSkew hBracket hB y hlag j e hδ hψ hg hcoef).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (integral_ray_normalization_le hlag.1 hd ha0 hf0 ha hf hf₂)
      (norm_nonneg _)) (norm_nonneg _)

/-- The first spatial transport derivative estimate from L5037–5039. Spatial
majorants of the time derivative and curvature enter through their L¹ and L²
time integrals on the actual ray's time interval. -/
theorem norm_covD_localizedRayTransportField_le_time_curvature_majorants
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ))
    (y : Fin 2 → ℝ) {lag : ℝ} (hlag : lag ∈ Ioo 0 (T - s)) (j : Fin 2) (e : E)
    {ψ : (Fin 2 → ℝ) → ℝ} {δ : Fin 2 → ℝ}
    (hδ : ∀ i, |δ i| < Real.pi) (hψ : ∀ᶠ z in 𝓝 δ, ψ z = 1)
    {a f : ℝ → ℝ}
    (ha0 : ∀ t ∈ Icc s (s + lag), 0 ≤ a t) (hf0 : ∀ t ∈ Icc s (s + lag), 0 ≤ f t)
    (ha : IntervalIntegrable a volume s (s + lag))
    (hf : IntervalIntegrable f volume s (s + lag))
    (hf₂ : IntervalIntegrable (fun t => f t ^ 2) volume s (s + lag))
    (hTime : ∀ t ∈ Ioc s (s + lag), ∀ x, ‖deriv (fun r => B r x) t j‖ ≤ a t)
    (hCurv : ∀ t ∈ Ioc s (s + lag), ∀ x i, ‖curvature S (B t) x i j‖ ≤ f t) :
    ‖covD act (B (s + lag)) j (localizedRayTransportField act hSkew hB.continuousOn ψ y lag e)
        (torusProj (y + δ))‖ ≤
      ‖act.toContinuousBilinearMap‖ *
        ((∫ t in s..(s + lag), a t) +
          ((∑ i : Fin 2, |δ i|) / Real.sqrt (3 * lag)) *
            Real.sqrt (∫ t in s..(s + lag), f t ^ 2)) * ‖e‖ :=
  norm_covD_localizedRayTransportField_le_time_curvature_majorants_lagWalls
    S act hSkew hBracket hB y (Ioo_subset_Ioc_self hlag) j e hδ hψ ha0 hf0 ha hf hf₂
    (fun t ht => hTime t (Ioo_subset_Ioc_self ht))
    (fun t ht => hCurv t (Ioo_subset_Ioc_self ht))

/-- Internal unweighted L¹ form of the first inequality of
eq:covd-parallel-transport-intermediate (L5037). -/
theorem norm_actualRayCurvatureIntegral_le_time_curvature_L1
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ))
    (y : Fin 2 → ℝ) {lag : ℝ} (hlag : lag ∈ Ioo 0 (T - s)) (j : Fin 2) (δ : Fin 2 → ℝ)
    {a f : ℝ → ℝ}
    (ha : IntervalIntegrable a volume s (s + lag))
    (hf : IntervalIntegrable f volume s (s + lag))
    (hTime : ∀ t ∈ Ioc s (s + lag), ∀ x, ‖deriv (fun r => B r x) t j‖ ≤ a t)
    (hCurv : ∀ t ∈ Ioc s (s + lag), ∀ x i, ‖curvature S (B t) x i j‖ ≤ f t) :
    ‖actualRayCurvatureIntegral act S.bracket.toContinuousBilinearMap hSkew hB.continuousOn
        y lag j δ‖ ≤
      ‖act.toContinuousBilinearMap‖ *
        ((∫ t in s..(s + lag), a t) + (∑ i : Fin 2, |δ i|) * lag⁻¹ * ∫ t in s..(s + lag), f t) := by
  have hai := intervalIntegrable_ray_affine hlag.1 ha
  have hfi := intervalIntegrable_ray_affine hlag.1 hf
  have hg : IntervalIntegrable (fun r => lag * a (s + r * lag) +
      (∑ i : Fin 2, |δ i|) * f (s + r * lag)) volume 0 1 :=
    (hai.const_mul lag).add (hfi.const_mul _)
  have hrg : IntervalIntegrable (fun r => r * (lag * a (s + r * lag) +
      (∑ i : Fin 2, |δ i|) * f (s + r * lag))) volume 0 1 := by
    simpa only [Pi.mul_apply, id_eq, mul_comm] using hg.continuousOn_mul continuousOn_id
  refine (norm_actualRayCurvatureIntegral_le_of_coefficient_le S act hSkew hB y hlag j δ hg
    fun r hr => norm_rayCoefficient_le_time_curvature S hlag.1 y δ j hTime hCurv hr).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [← integral_ray_majorant (∑ i : Fin 2, |δ i|) hlag.1 ha hf]
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hrg hg fun r hr => ?_
  have ht := ray_time_mem_Ioc (s := s) hlag.1 ⟨hr.1, hr.2.le⟩
  have ha0 : 0 ≤ a (s + r * lag) := (norm_nonneg _).trans (hTime _ ht (torusProj 0))
  have hf0 : 0 ≤ f (s + r * lag) := (norm_nonneg _).trans (hCurv _ ht (torusProj 0) j)
  exact mul_le_of_le_one_left (add_nonneg (mul_nonneg hlag.1.le ha0)
    (mul_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (δ i)) hf0)) hr.2.le

/-- Uniform partial-ray form: `|rδ|₁ / (r lag) = |δ|₁ / lag`, so the full-interval
majorant bounds every partial ray `(r lag, r δ)`, `r ∈ (0,1]`. -/
theorem norm_actualRayCurvatureIntegral_partialRay_le_time_curvature_L1
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ))
    (y : Fin 2 → ℝ) {lag : ℝ} (hlag : lag ∈ Ioo 0 (T - s)) (j : Fin 2) (δ : Fin 2 → ℝ)
    {a f : ℝ → ℝ}
    (ha : IntervalIntegrable a volume s (s + lag))
    (hf : IntervalIntegrable f volume s (s + lag))
    (hTime : ∀ t ∈ Ioc s (s + lag), ∀ x, ‖deriv (fun r => B r x) t j‖ ≤ a t)
    (hCurv : ∀ t ∈ Ioc s (s + lag), ∀ x i, ‖curvature S (B t) x i j‖ ≤ f t)
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    ‖actualRayCurvatureIntegral act S.bracket.toContinuousBilinearMap hSkew hB.continuousOn
        y (r * lag) j (r • δ)‖ ≤
      ‖act.toContinuousBilinearMap‖ *
        ((∫ t in s..(s + lag), a t) + (∑ i : Fin 2, |δ i|) * lag⁻¹ * ∫ t in s..(s + lag), f t) := by
  have hrl : 0 < r * lag := mul_pos hr.1 hlag.1
  have hrl_le : r * lag ≤ lag := mul_le_of_le_one_left hlag.1.le hr.2
  have hs : s ≤ s + r * lag := by linarith
  have hs' : s + r * lag ≤ s + lag := by linarith
  have hsub : Ioc s (s + r * lag) ⊆ Ioc s (s + lag) := Ioc_subset_Ioc_right hs'
  have hsub' : uIcc s (s + r * lag) ⊆ uIcc s (s + lag) := by
    rw [uIcc_of_le hs, uIcc_of_le (by linarith [hlag.1] : s ≤ s + lag)]
    exact Icc_subset_Icc_right hs'
  have hsum : (∑ i : Fin 2, |(r • δ) i|) = r * ∑ i : Fin 2, |δ i| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr.1]
  have hscale : (∑ i : Fin 2, |(r • δ) i|) * (r * lag)⁻¹ = (∑ i : Fin 2, |δ i|) * lag⁻¹ := by
    rw [hsum, mul_inv, show r * (∑ i : Fin 2, |δ i|) * (r⁻¹ * lag⁻¹) =
      r * r⁻¹ * ((∑ i : Fin 2, |δ i|) * lag⁻¹) by ring, mul_inv_cancel₀ hr.1.ne', one_mul]
  have h := norm_actualRayCurvatureIntegral_le_time_curvature_L1 S act hSkew hB y
    ⟨hrl, hrl_le.trans_lt hlag.2⟩ j (r • δ) (ha.mono_set hsub') (hf.mono_set hsub')
    (fun t ht x => hTime t (hsub ht) x) (fun t ht x i => hCurv t (hsub ht) x i)
  rw [hscale] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have ha0 : 0 ≤ᵐ[volume.restrict (Ioc s (s + lag))] a :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
      (norm_nonneg _).trans (hTime t ht (torusProj 0))
  have hf0 : 0 ≤ᵐ[volume.restrict (Ioc s (s + lag))] f :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
      (norm_nonneg _).trans (hCurv t ht (torusProj 0) j)
  have hd : 0 ≤ (∑ i : Fin 2, |δ i|) * lag⁻¹ :=
    mul_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (δ i)) (inv_nonneg.mpr hlag.1.le)
  exact add_le_add (intervalIntegral.integral_mono_interval le_rfl hs hs' ha0 ha)
    (mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_interval le_rfl hs hs' hf0 hf) hd)

private theorem norm_adjoint_comp_act_comp_transportAlongRay_le
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T lag r : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) (Icc s T ×ˢ univ))
    (y δ : Fin 2 → ℝ) (hlag : lag ∈ Icc 0 (T - s)) (hr : r ∈ Icc (0 : ℝ) 1)
    (Z : 𝔤) {b : ℝ} (hZ : ‖Z‖ ≤ b) :
    let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
    ‖(transportAlongRay act hSkew hB y lag δ r).adjoint.comp
        ((act.toContinuousBilinearMap Z).comp (transportAlongRay act hSkew hB y lag δ r))‖ ≤
      ‖act.toContinuousBilinearMap‖ * b := by
  intro _
  exact (norm_adjoint_comp_comp_transportAlongRay_le act hSkew hB y δ hlag hr _).trans
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left hZ (norm_nonneg _)))

omit [FiniteDimensional ℝ E] in
private theorem norm_trace_integrand_le {M K : Fin 2 → E →L[ℝ] E} {L : E →L[ℝ] E}
    {r m κ ℓ : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (hM : ∀ k, ‖M k‖ ≤ m) (hK : ∀ k, ‖K k‖ ≤ κ)
    (hL : ‖L‖ ≤ ℓ) :
    ‖r ^ 2 • ((∑ k : Fin 2, ((M k).comp (K k) - (K k).comp (M k))) - L)‖ ≤ 4 * κ * m + ℓ := by
  have hm : 0 ≤ m := (norm_nonneg _).trans (hM 0)
  have hκ : 0 ≤ κ := (norm_nonneg _).trans (hK 0)
  have hcomm (k : Fin 2) : ‖(M k).comp (K k) - (K k).comp (M k)‖ ≤ 2 * κ * m :=
    calc _ ≤ ‖(M k).comp (K k)‖ + ‖(K k).comp (M k)‖ := norm_sub_le _ _
      _ ≤ ‖M k‖ * ‖K k‖ + ‖K k‖ * ‖M k‖ :=
          add_le_add ((M k).opNorm_comp_le _) ((K k).opNorm_comp_le _)
      _ ≤ m * κ + κ * m := add_le_add (mul_le_mul (hM k) (hK k) (norm_nonneg _) hm)
          (mul_le_mul (hK k) (hM k) (norm_nonneg _) hκ)
      _ = 2 * κ * m := by ring
  have hsum : ‖∑ k : Fin 2, ((M k).comp (K k) - (K k).comp (M k))‖ ≤ 4 * κ * m := by
    rw [Fin.sum_univ_two]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ 2 * κ * m + 2 * κ * m := add_le_add (hcomm 0) (hcomm 1)
      _ = 4 * κ * m := by ring
  have hX := (norm_sub_le _ _).trans (add_le_add hsum hL)
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg r)]
  calc r ^ 2 * _ ≤ 1 * (4 * κ * m + ℓ) :=
        mul_le_mul (pow_le_one₀ hr.1.le hr.2) hX (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- Trace bound (L5047–5057) from `sum_fderiv_actualRayCurvatureIntegral_diag_of_isYMFlowOn`. -/
private theorem norm_sum_fderiv_actualRayCurvatureIntegral_le
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ} (hYM : IsYMFlowOn S (Icc s T) B)
    (y : Fin 2 → ℝ) {lag : ℝ} (hlag : lag ∈ Ioo 0 (T - s)) (δ : Fin 2 → ℝ)
    {a f : ℝ → ℝ}
    (ha : IntervalIntegrable a volume s (s + lag))
    (hf : IntervalIntegrable f volume s (s + lag))
    (hTime : ∀ t ∈ Ioc s (s + lag), ∀ x j, ‖deriv (fun r => B r x) t j‖ ≤ a t)
    (hCurv : ∀ t ∈ Ioc s (s + lag), ∀ x i j, ‖curvature S (B t) x i j‖ ≤ f t) :
    ‖∑ k : Fin 2, fderiv ℝ (actualRayCurvatureIntegral act S.bracket.toContinuousBilinearMap
      hSkew hYM.1.continuousOn y lag k) δ (Pi.single k 1)‖ ≤
      4 * (‖act.toContinuousBilinearMap‖ * ((∫ t in s..(s + lag), a t) +
          (∑ i : Fin 2, |δ i|) * lag⁻¹ * ∫ t in s..(s + lag), f t)) *
        (‖act.toContinuousBilinearMap‖ * ((∫ t in s..(s + lag), a t) +
          (∑ i : Fin 2, |δ i|) * lag⁻¹ * ∫ t in s..(s + lag), f t)) +
      ‖act.toContinuousBilinearMap‖ *
        ((∑ i : Fin 2, |δ i|) * (lag⁻¹ * ∫ t in s..(s + lag), a t)) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hlagI : lag ∈ Icc 0 (T - s) := Ioo_subset_Icc_self hlag
  have hai := intervalIntegrable_ray_affine hlag.1 ha
  have hfi := intervalIntegrable_ray_affine hlag.1 hf
  have h₁ : IntervalIntegrable (fun r => 4 * (‖act.toContinuousBilinearMap‖ *
      ((∫ t in s..(s + lag), a t) + (∑ i : Fin 2, |δ i|) * lag⁻¹ * ∫ t in s..(s + lag), f t)) *
      (‖act.toContinuousBilinearMap‖ * (lag * a (s + r * lag) +
        (∑ i : Fin 2, |δ i|) * f (s + r * lag)))) volume 0 1 :=
    (((hai.const_mul lag).add (hfi.const_mul _)).const_mul _).const_mul _
  have h₂ : IntervalIntegrable (fun r => ‖act.toContinuousBilinearMap‖ *
      ((∑ i : Fin 2, |δ i|) * a (s + r * lag))) volume 0 1 :=
    (hai.const_mul _).const_mul _
  rw [sum_fderiv_actualRayCurvatureIntegral_diag_of_isYMFlowOn S act hSkew hBracket hYM y hlag δ]
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall fun r hr => ?_) (h₁.add h₂)).trans_eq ?_
  · dsimp only
    have ht := ray_time_mem_Ioc (s := s) hlag.1 hr
    have hD : ‖∑ i : Fin 2, δ i • deriv (fun r' => B r' (torusProj (y + r • δ)))
        (s + r * lag) i‖ ≤ (∑ i : Fin 2, |δ i|) * a (s + r * lag) := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hTime _ ht _ i) (abs_nonneg _)
    exact norm_trace_integrand_le hr
      (fun k => norm_adjoint_comp_act_comp_transportAlongRay_le act hSkew hYM.1.continuousOn
        y δ hlagI (Ioc_subset_Icc_self hr) _ (norm_rayCoefficient_le_time_curvature S hlag.1
          y δ k (fun t ht x => hTime t ht x k) (fun t ht x i => hCurv t ht x i k) hr))
      (fun k => norm_actualRayCurvatureIntegral_partialRay_le_time_curvature_L1 S act hSkew
        hYM.1 y hlag k δ ha hf (fun t ht x => hTime t ht x k)
        (fun t ht x i => hCurv t ht x i k) hr)
      (norm_adjoint_comp_act_comp_transportAlongRay_le act hSkew hYM.1.continuousOn
        y δ hlagI (Ioc_subset_Icc_self hr) _ hD)
  · rw [intervalIntegral.integral_add h₁ h₂]
    simp only [intervalIntegral.integral_const_mul]
    rw [integral_ray_majorant _ hlag.1 ha hf, integral_ray_affine a hlag.1]

omit [FiniteDimensional ℝ E] in
private theorem norm_apply_apply_le {L : E →L[ℝ] E} {κ : ℝ} (hL : ‖L‖ ≤ κ) (e : E) :
    ‖L (L e)‖ ≤ κ * κ * ‖e‖ := by
  have hκ : 0 ≤ κ := (norm_nonneg _).trans hL
  calc ‖L (L e)‖ ≤ ‖L‖ * ‖L e‖ := L.le_opNorm _
    _ ≤ κ * (κ * ‖e‖) := mul_le_mul hL ((L.le_opNorm e).trans
        (mul_le_mul_of_nonneg_right hL (norm_nonneg _))) (norm_nonneg _) hκ
    _ = κ * κ * ‖e‖ := (mul_assoc _ _ _).symm

omit [FiniteDimensional ℝ E] in
private theorem norm_add_add_apply_le {X₀ X₁ e : E} {F₀ F₁ : E →L[ℝ] E} {p q : ℝ}
    (hX₀ : ‖X₀‖ ≤ p * ‖e‖) (hX₁ : ‖X₁‖ ≤ p * ‖e‖) (hF : ‖F₀ + F₁‖ ≤ q) :
    ‖X₀ + F₀ e + (X₁ + F₁ e)‖ ≤ (2 * p + q) * ‖e‖ := by
  have h : X₀ + F₀ e + (X₁ + F₁ e) = X₀ + X₁ + (F₀ + F₁) e := by
    rw [add_apply]
    abel
  rw [h]
  calc _ ≤ ‖X₀‖ + ‖X₁‖ + ‖(F₀ + F₁) e‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ p * ‖e‖ + p * ‖e‖ + q * ‖e‖ := add_le_add (add_le_add hX₀ hX₁)
        (((F₀ + F₁).le_opNorm e).trans (mul_le_mul_of_nonneg_right hF (norm_nonneg _)))
    _ = (2 * p + q) * ‖e‖ := by ring

/-- Internal form of eq:cov-laplacian-parallel-transport-estimate (L5026–5030) before the
final Cauchy–Schwarz step, on the cutoff plateau (L5047–5057). -/
theorem norm_covLap_localizedRayTransportField_le_time_curvature_L1
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ} (hYM : IsYMFlowOn S (Icc s T) B)
    (y : Fin 2 → ℝ) {lag : ℝ} (hlag : lag ∈ Ioo 0 (T - s)) (e : E)
    {ψ : (Fin 2 → ℝ) → ℝ} {δ : Fin 2 → ℝ}
    (hδ : ∀ i, |δ i| < Real.pi) (hψ : ∀ᶠ z in 𝓝 δ, ψ z = 1)
    {a f : ℝ → ℝ}
    (ha : IntervalIntegrable a volume s (s + lag))
    (hf : IntervalIntegrable f volume s (s + lag))
    (hTime : ∀ t ∈ Ioc s (s + lag), ∀ x j, ‖deriv (fun r => B r x) t j‖ ≤ a t)
    (hCurv : ∀ t ∈ Ioc s (s + lag), ∀ x i j, ‖curvature S (B t) x i j‖ ≤ f t) :
    ‖covLap act (B (s + lag)) (localizedRayTransportField act hSkew hYM.1.continuousOn ψ y lag e)
        (torusProj (y + δ))‖ ≤
      (6 * ‖act.toContinuousBilinearMap‖ ^ 2 * ((∫ t in s..(s + lag), a t) +
          (∑ i : Fin 2, |δ i|) * lag⁻¹ * ∫ t in s..(s + lag), f t) ^ 2 +
        ‖act.toContinuousBilinearMap‖ * (∑ i : Fin 2, |δ i|) * lag⁻¹ *
          ∫ t in s..(s + lag), a t) * ‖e‖ := by
  have hsq (k : Fin 2) :
      covD act (B (s + lag)) k (covD act (B (s + lag)) k
          (localizedRayTransportField act hSkew hYM.1.continuousOn ψ y lag e))
        (torusProj (y + δ)) =
      transportAlongRay act hSkew hYM.1.continuousOn y lag δ 1
        (actualRayCurvatureIntegral act S.bracket.toContinuousBilinearMap hSkew
            hYM.1.continuousOn y lag k δ
          (actualRayCurvatureIntegral act S.bracket.toContinuousBilinearMap hSkew
            hYM.1.continuousOn y lag k δ e) +
        fderiv ℝ (actualRayCurvatureIntegral act S.bracket.toContinuousBilinearMap hSkew
          hYM.1.continuousOn y lag k) δ (Pi.single k 1) e) :=
    covD_covD_localizedRayTransportField act S.bracket.toContinuousBilinearMap hSkew hBracket
      hYM.1 y hlag k k e hδ hψ
  have hT := norm_sum_fderiv_actualRayCurvatureIntegral_le S act hSkew hBracket hYM y hlag δ
    ha hf hTime hCurv
  rw [Fin.sum_univ_two] at hT
  have hI (k : Fin 2) := norm_actualRayCurvatureIntegral_le_time_curvature_L1 S act hSkew
    hYM.1 y hlag k δ ha hf (fun t ht x => hTime t ht x k) (fun t ht x i => hCurv t ht x i k)
  rw [covLap, Fin.sum_univ_two, hsq 0, hsq 1, ← map_add,
    norm_transportAlongRay_apply act hSkew hYM.1.continuousOn y δ (Ioo_subset_Icc_self hlag)
      ⟨zero_le_one, le_rfl⟩]
  exact (norm_add_add_apply_le (norm_apply_apply_le (hI 0) e) (norm_apply_apply_le (hI 1) e)
    hT).trans_eq (by ring)

private theorem integral_ray_curvature_le_L2 {s lag : ℝ} {f : ℝ → ℝ} (hlag : 0 < lag)
    (hf : IntervalIntegrable f volume s (s + lag))
    (hf₂ : IntervalIntegrable (fun t => f t ^ 2) volume s (s + lag))
    (hf₀ : ∀ t ∈ Ioc s (s + lag), 0 ≤ f t) :
    (∫ t in s..(s + lag), f t) ≤ Real.sqrt lag * Real.sqrt (∫ t in s..(s + lag), f t ^ 2) := by
  let μ := (volume : Measure ℝ).restrict (Ioc s (s + lag))
  have hs := le_add_of_nonneg_right (a := s) hlag.le
  have hfLp : MemLp f (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
    exact (memLp_two_iff_integrable_sq hf.1.aestronglyMeasurable).2 hf₂.1
  have hOne : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
    exact (memLp_two_iff_integrable_sq continuous_const.aestronglyMeasurable).2
      ((continuous_const (y := (1 : ℝ) ^ 2)).intervalIntegrable s (s + lag)).1
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (ae_of_all _ fun _ => zero_le_one) (ae_restrict_of_forall_mem measurableSet_Ioc hf₀) hOne hfLp
  simpa only [μ, intervalIntegral.integral_of_le hs, one_mul, Real.rpow_two,
    ← Real.sqrt_eq_rpow, one_pow, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_Ioc, add_sub_cancel_left, ENNReal.toReal_ofReal hlag.le, measureReal_def] using h

/-- The Yang–Mills transport Laplacian on the cutoff plateau is controlled by
the time derivative in L¹ and the spatial curvature in L² (TeX L5026–5030). -/
theorem norm_covLap_localizedRayTransportField_le_time_curvature_majorants
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ} (hYM : IsYMFlowOn S (Icc s T) B)
    (y : Fin 2 → ℝ) {lag : ℝ} (hlag : lag ∈ Ioo 0 (T - s)) (e : E)
    {ψ : (Fin 2 → ℝ) → ℝ} {δ : Fin 2 → ℝ}
    (hδ : ∀ i, |δ i| < Real.pi) (hψ : ∀ᶠ z in 𝓝 δ, ψ z = 1)
    {a f : ℝ → ℝ}
    (ha : IntervalIntegrable a volume s (s + lag))
    (hf : IntervalIntegrable f volume s (s + lag))
    (hf₂ : IntervalIntegrable (fun t => f t ^ 2) volume s (s + lag))
    (hTime : ∀ t ∈ Ioc s (s + lag), ∀ x j, ‖deriv (fun r => B r x) t j‖ ≤ a t)
    (hCurv : ∀ t ∈ Ioc s (s + lag), ∀ x i j, ‖curvature S (B t) x i j‖ ≤ f t) :
    ‖covLap act (B (s + lag)) (localizedRayTransportField act hSkew hYM.1.continuousOn ψ y lag e)
        (torusProj (y + δ))‖ ≤
      (6 * ‖act.toContinuousBilinearMap‖ ^ 2 * ((∫ t in s..(s + lag), a t) +
          ((∑ i : Fin 2, |δ i|) / Real.sqrt lag) *
            Real.sqrt (∫ t in s..(s + lag), f t ^ 2)) ^ 2 +
        ‖act.toContinuousBilinearMap‖ * (∑ i : Fin 2, |δ i|) * lag⁻¹ *
          ∫ t in s..(s + lag), a t) * ‖e‖ := by
  let d := ∑ i : Fin 2, |δ i|
  let A := ∫ t in s..(s + lag), a t
  let F₁ := ∫ t in s..(s + lag), f t
  let F₂ := Real.sqrt (∫ t in s..(s + lag), f t ^ 2)
  have hd : 0 ≤ d := Finset.sum_nonneg fun i _ => abs_nonneg (δ i)
  have hs := le_add_of_nonneg_right (a := s) hlag.1.le
  have ha₀ (t : ℝ) (ht : t ∈ Ioc s (s + lag)) : 0 ≤ a t :=
    (norm_nonneg _).trans (hTime t ht (torusProj 0) 0)
  have hf₀ (t : ℝ) (ht : t ∈ Ioc s (s + lag)) : 0 ≤ f t :=
    (norm_nonneg _).trans (hCurv t ht (torusProj 0) 0 1)
  have hA : 0 ≤ A := by
    rw [show A = ∫ t in s..(s + lag), a t by rfl, intervalIntegral.integral_of_le hs]
    exact integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioc ha₀)
  have hF : 0 ≤ F₁ := by
    rw [show F₁ = ∫ t in s..(s + lag), f t by rfl, intervalIntegral.integral_of_le hs]
    exact integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioc hf₀)
  have hCompare : A + d * lag⁻¹ * F₁ ≤ A + d / Real.sqrt lag * F₂ := by
    apply add_le_add_right
    calc
      _ ≤ d * lag⁻¹ * (Real.sqrt lag * F₂) :=
        mul_le_mul_of_nonneg_left (integral_ray_curvature_le_L2 hlag.1 hf hf₂ hf₀)
          (mul_nonneg hd (inv_nonneg.2 hlag.1.le))
      _ = _ := by
        field_simp [hlag.1.ne', (Real.sqrt_pos.2 hlag.1).ne']
        rw [Real.sq_sqrt hlag.1.le]
  refine (norm_covLap_localizedRayTransportField_le_time_curvature_L1
    S act hSkew hBracket hYM y hlag e hδ hψ ha hf hTime hCurv).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (add_nonneg hA (mul_nonneg (mul_nonneg hd (inv_nonneg.2 hlag.1.le)) hF))
    hCompare 2

/-- Operator norm of the terminal-time variation at fixed displacement
(TeX L5024 and L5041). -/
theorem norm_fderiv_transportAlongRay_lag_le_time_L1
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y δ : Fin 2 → ℝ)
    {lag : ℝ} (hlag : lag ∈ Ioo 0 (T - s)) {a : ℝ → ℝ}
    (ha : IntervalIntegrable a volume s (s + lag))
    (hTime : ∀ t ∈ Ioc s (s + lag), ∀ x j, ‖deriv (fun r => B r x) t j‖ ≤ a t) :
    ‖fderiv ℝ (fun q : ℝ × (Fin 2 → ℝ) =>
      transportAlongRay act hSkew hB.continuousOn y q.1 q.2 1) (lag, δ) (1, 0)‖ ≤
      ‖act.toContinuousBilinearMap‖ * ((∑ i : Fin 2, |δ i|) *
        (lag⁻¹ * ∫ t in s..(s + lag), a t)) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let P (r : ℝ) := transportAlongRay act hSkew hB.continuousOn y lag δ r
  let Z := fderiv ℝ (fun q : ℝ × (Fin 2 → ℝ) =>
    transportAlongRay act hSkew hB.continuousOn y q.1 q.2 1) (lag, δ) (1, 0)
  let d := ∑ i : Fin 2, |δ i|
  have hlagI : lag ∈ Icc 0 (T - s) := Ioo_subset_Icc_self hlag
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hinv : (P 1).comp (P 1).adjoint = ContinuousLinearMap.id ℝ E :=
    (transportAlongRay_adjoint_inverse act hSkew hB.continuousOn y δ hlagI h1).2
  have hnorm : ‖Z‖ ≤ ‖(P 1).adjoint.comp Z‖ := by
    have hZ : Z = (P 1).comp ((P 1).adjoint.comp Z) := by
      rw [← ContinuousLinearMap.comp_assoc, hinv, ContinuousLinearMap.id_comp]
    calc
      _ = ‖(P 1).comp ((P 1).adjoint.comp Z)‖ := congrArg norm hZ
      _ ≤ ‖P 1‖ * ‖(P 1).adjoint.comp Z‖ := (P 1).opNorm_comp_le _
      _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _)
        (norm_transportAlongRay_le_one act hSkew hB.continuousOn y δ hlagI h1)
  refine hnorm.trans ?_
  dsimp only [P, Z]
  rw [adjoint_comp_fderiv_transportAlongRay_eq_integral act hSkew hB y (p := (lag, δ)) hlag
    (1, 0), norm_neg]
  have hmaj : IntervalIntegrable (fun r => ‖act.toContinuousBilinearMap‖ * (d * a (s + r * lag)))
      volume 0 1 := ((intervalIntegrable_ray_affine hlag.1 ha).const_mul _).const_mul _
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall fun r hr => ?_) hmaj).trans_eq ?_
  · dsimp only
    rw [fderiv_connectionAlongRay_lag_apply hB y δ hlag hr]
    have ht := ray_time_mem_Ioc (s := s) hlag.1 hr
    have hD : ‖∑ i : Fin 2, δ i • deriv (fun r' => B r' (torusProj (y + r • δ)))
        (s + r * lag) i‖ ≤ d * a (s + r * lag) := by
      rw [show d = ∑ i : Fin 2, |δ i| by rfl, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hTime _ ht _ i) (abs_nonneg _)
    have hrD : ‖r • ∑ i : Fin 2, δ i • deriv (fun r' => B r' (torusProj (y + r • δ)))
        (s + r * lag) i‖ ≤ d * a (s + r * lag) := by
      rw [norm_smul, Real.norm_of_nonneg hr.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans hD
    exact norm_adjoint_comp_act_comp_transportAlongRay_le act hSkew hB.continuousOn
      y δ hlagI (Ioc_subset_Icc_self hr) _ hrD
  · simp only [intervalIntegral.integral_const_mul, integral_ray_affine a hlag.1, d]

/-- The terminal-time path is differentiable and its derivative satisfies the
same L¹ bound when expressed as a one-variable derivative in the lag. -/
theorem norm_deriv_transportAlongRay_lag_le_time_L1
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y δ : Fin 2 → ℝ)
    {lag : ℝ} (hlag : lag ∈ Ioo 0 (T - s)) {a : ℝ → ℝ}
    (ha : IntervalIntegrable a volume s (s + lag))
    (hTime : ∀ t ∈ Ioc s (s + lag), ∀ x j, ‖deriv (fun r => B r x) t j‖ ≤ a t) :
    DifferentiableAt ℝ (fun l => transportAlongRay act hSkew hB.continuousOn y l δ 1) lag ∧
      ‖deriv (fun l => transportAlongRay act hSkew hB.continuousOn y l δ 1) lag‖ ≤
        ‖act.toContinuousBilinearMap‖ * ((∑ i : Fin 2, |δ i|) *
          (lag⁻¹ * ∫ t in s..(s + lag), a t)) := by
  let P (q : ℝ × (Fin 2 → ℝ)) := transportAlongRay act hSkew hB.continuousOn y q.1 q.2 1
  have hP : DifferentiableAt ℝ P (lag, δ) :=
    ((contDiffOn_transportAlongRay act hSkew hB y).contDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hlag, mem_univ _⟩)).differentiableAt (by simp)
  have hline : HasDerivAt (fun l : ℝ => (l, δ)) (1, 0) lag :=
    (hasDerivAt_id lag).prodMk (hasDerivAt_const lag δ)
  have hD := hP.hasFDerivAt.comp_hasDerivAt lag hline
  change HasDerivAt (fun l => transportAlongRay act hSkew hB.continuousOn y l δ 1)
    (fderiv ℝ P (lag, δ) (1, 0)) lag at hD
  refine ⟨hD.differentiableAt, ?_⟩
  rw [hD.deriv]
  exact norm_fderiv_transportAlongRay_lag_le_time_L1 act hSkew hB y δ hlag ha hTime

end YangMillsGlobal

end
