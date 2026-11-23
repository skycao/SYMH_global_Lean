module

public import YangMillsGlobal.Heat.ActualRayCurvatureVariation
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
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
        y lag j δ‖ ≤ ‖act.toContinuousBilinearMap‖ * ∫ r in (0 : ℝ)..1, r * g r := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hlag' : lag ∈ Icc 0 (T - s) := Ioo_subset_Icc_self hlag
  rw [actualRayCurvatureIntegral_eq_integral_time_add_curvature S act hSkew hB y hlag j δ,
    ← intervalIntegral.integral_const_mul]
  have hrg : IntervalIntegrable (fun r => r * g r) volume 0 1 := by
    simpa only [Pi.mul_apply, id_eq, mul_comm] using hg.continuousOn_mul continuousOn_id
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall fun r hr => ?_) (hrg.const_mul _)
  dsimp only
  rw [norm_smul, Real.norm_of_nonneg hr.1.le]
  calc r * ‖_‖ ≤ r * ‖act.toContinuousBilinearMap
          (lag • deriv (fun r' => B r' (torusProj (y + r • δ))) (s + r * lag) j
            + ∑ i, δ i • curvature S (B (s + r * lag)) (torusProj (y + r • δ)) i j)‖ :=
        mul_le_mul_of_nonneg_left (norm_adjoint_comp_comp_transportAlongRay_le act hSkew
          hB.continuousOn y δ hlag' (Ioc_subset_Icc_self hr) _) hr.1.le
    _ ≤ r * (‖act.toContinuousBilinearMap‖ * g r) :=
        mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left (hcoef r hr) (norm_nonneg _))) hr.1.le
    _ = ‖act.toContinuousBilinearMap‖ * (r * g r) := by ring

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
      ‖act.toContinuousBilinearMap‖ * (∫ r in (0 : ℝ)..1, r * g r) * ‖e‖ := by
  have hsT : s < T := sub_pos.mp (hlag.1.trans hlag.2)
  have h := (covD_localizedRayTransportField_eventuallyEq_curvatureIntegral act
    S.bracket.toContinuousBilinearMap hSkew hBracket hB y hsT (Ioo_subset_Icc_self hlag)
    j e hδ hψ).self_of_nhds
  simp only [add_sub_cancel_left] at h
  rw [h, norm_transportAlongRay_apply act hSkew hB.continuousOn y δ
    (Ioo_subset_Icc_self hlag) ⟨zero_le_one, le_rfl⟩]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    (norm_actualRayCurvatureIntegral_le_of_coefficient_le S act hSkew hB y hlag j δ hg hcoef)
    (norm_nonneg _))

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
  have hAi : IntervalIntegrable A volume 0 1 := (intervalIntegrable_ray_affine hlag ha).const_mul lag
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
            Real.sqrt (∫ t in s..(s + lag), f t ^ 2)) * ‖e‖ := by
  let d := ∑ i : Fin 2, |δ i|
  have hd : 0 ≤ d := Finset.sum_nonneg fun i _ => abs_nonneg (δ i)
  let g (r : ℝ) := lag * a (s + r * lag) + d * f (s + r * lag)
  have hg : IntervalIntegrable g volume 0 1 :=
    ((intervalIntegrable_ray_affine hlag.1 ha).const_mul lag).add
      ((intervalIntegrable_ray_affine hlag.1 hf).const_mul d)
  have hcoef (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) :
      ‖lag • deriv (fun r' => B r' (torusProj (y + r • δ))) (s + r * lag) j
        + ∑ i, δ i • curvature S (B (s + r * lag)) (torusProj (y + r • δ)) i j‖ ≤ g r := by
    let t := s + r * lag
    let x := torusProj (y + r • δ)
    have ht : t ∈ Ioc s (s + lag) := by
      exact ⟨lt_add_of_pos_right _ (mul_pos hr.1 hlag.1),
        add_le_add_right (by simpa using mul_le_mul_of_nonneg_right hr.2 hlag.1.le) s⟩
    have htB : ‖lag • deriv (fun r' => B r' x) t j‖ ≤ lag * a t := by
      rw [norm_smul, Real.norm_of_nonneg hlag.1.le]
      exact mul_le_mul_of_nonneg_left (hTime t ht x) hlag.1.le
    have hF : ‖∑ i : Fin 2, δ i • curvature S (B t) x i j‖ ≤ d * f t := by
      dsimp only [d]
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hCurv t ht x i) (abs_nonneg _)
    exact (norm_add_le _ _).trans (add_le_add htB hF)
  refine (norm_covD_localizedRayTransportField_le_of_coefficient_le
    S act hSkew hBracket hB y hlag j e hδ hψ hg hcoef).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (integral_ray_normalization_le hlag.1 hd ha0 hf0 ha hf hf₂)
      (norm_nonneg _)) (norm_nonneg _)

end YangMillsGlobal

end
