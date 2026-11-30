/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import YangMillsGlobal.Heat.CurvatureKernelBounds
import YangMillsGlobal.Heat.KernelRowBounds
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.PositiveTimeKernelRepresentation
import YangMillsGlobal.Stochastic.RefinedExpectations
import YangMillsGlobal.YMFlow.FlatHeat.Fourier

/-! # The refined fluctuation integral bound

Internal helpers for #107 and `Yang-Mills_Global.tex` §10.3, L13136–13222.
The estimates cover the window integral, linear pairings, and the second-chaos bracket kernel. -/

public section

open MeasureTheory Set

namespace YangMillsGlobal

/-! ## `e:boundIntegral` (L13220–13222) → Stochastic/RefinedFluctuations.lean

Window form `[a, σ]` (Q4); the printed case is `a = 0`. -/

/-- The right endpoint is null for restricted volume. -/
private theorem ae_mem_Ico_on_Icc (a σ : ℝ) :
    ∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc a σ), x ∈ Ico a σ := by
  rw [← Measure.restrict_congr_set Ico_ae_eq_Icc]
  exact ae_restrict_mem measurableSet_Ico

/-- Evaluate the inner time integral away from the singular corner. -/
private theorem ae_sliceIntegral_inv_two_mul_sub_sub_self {a σ : ℝ} (haσ : a ≤ σ) :
    (fun x => ∫ y in Icc a σ, (2 * σ - x - y)⁻¹) =ᵐ[volume.restrict (Icc a σ)]
      (fun x => Real.log (2 * σ - a - x) - Real.log (σ - x)) := by
  filter_upwards [ae_mem_Ico_on_Icc a σ] with x hx
  have hupper : 0 < 2 * σ - x - σ := by linarith [hx.2]
  have hlower : 0 < 2 * σ - x - a := by linarith [hx.2]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le haσ,
    intervalIntegral.integral_comp_sub_left (fun y : ℝ => y⁻¹) (2 * σ - x),
    integral_inv_of_pos hupper hlower, Real.log_div hlower.ne' hupper.ne']
  rw [show 2 * σ - x - a = 2 * σ - a - x by ring,
    show 2 * σ - x - σ = σ - x by ring]

/-- Translated logarithms are interval integrable. -/
private theorem intervalIntegrable_log_sub_left (a σ c : ℝ) :
    IntervalIntegrable (fun x => Real.log (c - x)) volume a σ := by
  simpa only [sub_sub_cancel] using
    (intervalIntegral.intervalIntegrable_log' (a := c - a) (b := c - σ)).comp_sub_left c

/-- The inverse lag decreases when the terminal time increases. -/
private theorem ae_inv_two_mul_sub_sub_le_self {a σ t : ℝ} (hσt : σ ≤ t) :
    ∀ᵐ p : ℝ × ℝ ∂volume.restrict (Icc a σ ×ˢ Icc a σ),
      0 ≤ (2 * t - p.1 - p.2)⁻¹ ∧ (2 * t - p.1 - p.2)⁻¹ ≤ (2 * σ - p.1 - p.2)⁻¹ := by
  have hs : Ico a σ ×ˢ Icc a σ =ᵐ[(volume : Measure ℝ).prod volume] Icc a σ ×ˢ Icc a σ :=
    Measure.set_prod_ae_eq Ico_ae_eq_Icc Filter.EventuallyEq.rfl
  rw [Measure.volume_eq_prod, ← Measure.restrict_congr_set hs]
  filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Icc)] with p hp
  have hσ : 0 < 2 * σ - p.1 - p.2 := by linarith [hp.1.2, hp.2.2]
  have hst : 2 * σ - p.1 - p.2 ≤ 2 * t - p.1 - p.2 := by linarith
  exact ⟨inv_nonneg.mpr (hσ.le.trans hst), inv_anti₀ hσ hst⟩

/-- Internal (L13220–13222, `e:boundIntegral`). For `a ≤ σ ≤ t` the kernel `(2t − s₁ − s₂)⁻¹` is
integrable on `[a, σ]²`: it is bounded for `t > σ`; at `t = σ` the only singularity is
`((σ − s₁) + (σ − s₂))⁻¹` at the corner, integrable in two dimensions (the junk value `0⁻¹ = 0`
sits on a single point); for `a = σ` the square is a null set. -/
theorem integrableOn_inv_two_mul_sub_sub {a σ t : ℝ} (haσ : a ≤ σ) (hσt : σ ≤ t) :
    IntegrableOn (fun p : ℝ × ℝ => (2 * t - p.1 - p.2)⁻¹) (Icc a σ ×ˢ Icc a σ) := by
  have hmeas (u : ℝ) : Measurable (fun p : ℝ × ℝ => (2 * u - p.1 - p.2)⁻¹) := by
    fun_prop
  have hself : IntegrableOn (fun p : ℝ × ℝ => (2 * σ - p.1 - p.2)⁻¹) (Icc a σ ×ˢ Icc a σ) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    refine (integrable_prod_iff (hmeas σ).aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae_mem_Ico_on_Icc a σ] with x hx
      have hcont : Continuous (fun y : ℝ => 2 * σ - x - y) := by fun_prop
      refine (hcont.continuousOn.inv₀ ?_).integrableOn_Icc
      intro y hy
      exact ne_of_gt (by linarith [hx.2, hy.2])
    · have hlog := (intervalIntegrable_log_sub_left a σ (2 * σ - a)).sub
        (intervalIntegrable_log_sub_left a σ σ)
      refine ((intervalIntegrable_iff_integrableOn_Icc_of_le haσ).mp hlog).congr ?_
      refine (ae_sliceIntegral_inv_two_mul_sub_sub_self haσ).symm.trans ?_
      filter_upwards [ae_mem_Ico_on_Icc a σ] with x hx
      apply setIntegral_congr_fun measurableSet_Icc
      intro y hy
      exact (Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [hx.2, hy.2]))).symm
  have hle := ae_inv_two_mul_sub_sub_le_self (a := a) hσt
  exact hself.mono_nonneg (hmeas t).aestronglyMeasurable (hle.mono fun _ h => h.1)
    (hle.mono fun _ h => h.2)

/-- Identify the integral over the closed square with the iterated time integral. -/
private theorem setIntegral_inv_two_mul_sub_sub_eq_intervalIntegral {a σ t : ℝ}
    (haσ : a ≤ σ) (hσt : σ ≤ t) :
    (∫ p in Icc a σ ×ˢ Icc a σ, (2 * t - p.1 - p.2)⁻¹) =
      ∫ x in a..σ, ∫ y in a..σ, (2 * t - x - y)⁻¹ := by
  have h := integrableOn_inv_two_mul_sub_sub haσ hσt
  rw [Measure.volume_eq_prod] at h ⊢
  rw [setIntegral_prod _ h]
  simp_rw [intervalIntegral.integral_of_le haσ, integral_Icc_eq_integral_Ioc]

/-- Compute the corner-case integral from the two logarithmic primitives. -/
private theorem intervalIntegral_inv_two_mul_sub_sub_self {a σ : ℝ} (haσ : a ≤ σ) :
    (∫ x in a..σ, ∫ y in a..σ, (2 * σ - x - y)⁻¹) = 2 * (σ - a) * Real.log 2 := by
  calc
    _ = ∫ x in a..σ, Real.log (2 * σ - a - x) - Real.log (σ - x) := by
      simp_rw [intervalIntegral.integral_of_le haσ, ← integral_Icc_eq_integral_Ioc]
      exact integral_congr_ae (ae_sliceIntegral_inv_two_mul_sub_sub_self haσ)
    _ = _ := by
      rw [intervalIntegral.integral_sub (intervalIntegrable_log_sub_left a σ (2 * σ - a))
        (intervalIntegrable_log_sub_left a σ σ),
        intervalIntegral.integral_comp_sub_left Real.log (2 * σ - a),
        intervalIntegral.integral_comp_sub_left Real.log σ,
        show 2 * σ - a - σ = σ - a by ring, show 2 * σ - a - a = 2 * (σ - a) by ring,
        sub_self, integral_log, integral_log]
      by_cases h : σ - a = 0
      · simp [h]
      · rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) h]
        ring

/-- Internal (L13220–13222, `e:boundIntegral`, explicit constant). For `a ≤ σ ≤ t`,
`∫∫_{[a,σ]²} (2t − s₁ − s₂)⁻¹ ≤ 2(σ − a) log 2` (the integrand decreases in `t`). -/
theorem setIntegral_inv_two_mul_sub_sub_le {a σ t : ℝ} (haσ : a ≤ σ) (hσt : σ ≤ t) :
    (∫ p in Icc a σ ×ˢ Icc a σ, (2 * t - p.1 - p.2)⁻¹) ≤ 2 * (σ - a) * Real.log 2 := by
  calc
    _ ≤ ∫ p in Icc a σ ×ˢ Icc a σ, (2 * σ - p.1 - p.2)⁻¹ :=
      setIntegral_mono_ae_restrict (integrableOn_inv_two_mul_sub_sub haσ hσt)
        (integrableOn_inv_two_mul_sub_sub haσ le_rfl)
        ((ae_inv_two_mul_sub_sub_le_self hσt).mono fun _ h => h.2)
    _ = _ := (setIntegral_inv_two_mul_sub_sub_eq_intervalIntegral haσ le_rfl).trans
      (intervalIntegral_inv_two_mul_sub_sub_self haσ)

/-- Internal (L13221, middle integral of `e:boundIntegral`). At `t = σ` the value is exactly
`2(σ − a) log 2`: with `u = σ − s₁`, `v = σ − s₂`, `ℓ = σ − a`,
`∫₀^ℓ (log(ℓ + v) − log v) dv = 2ℓ log 2`. -/
theorem setIntegral_inv_two_mul_sub_sub_self {a σ : ℝ} (haσ : a ≤ σ) :
    (∫ p in Icc a σ ×ˢ Icc a σ, (2 * σ - p.1 - p.2)⁻¹) = 2 * (σ - a) * Real.log 2 := by
  rw [setIntegral_inv_two_mul_sub_sub_eq_intervalIntegral haσ le_rfl,
    intervalIntegral_inv_two_mul_sub_sub_self haσ]

/-- Internal (L13220–13222, iterated form as written in the source). For `a ≤ σ ≤ t`,
`∫_a^σ ∫_a^σ (2t − s₁ − s₂)⁻¹ ds₂ ds₁ ≤ 2(σ − a) log 2`. At `t = σ` the inner integral is the
junk value `0` only on the null slice `s₁ = σ`; elsewhere it is `log((2σ − s₁ − a)/(σ − s₁))`,
and Fubini with `integrableOn_inv_two_mul_sub_sub` reduces to the set-integral bound. -/
theorem intervalIntegral_inv_two_mul_sub_sub_le {a σ t : ℝ} (haσ : a ≤ σ) (hσt : σ ≤ t) :
    (∫ s₁ in a..σ, ∫ s₂ in a..σ, (2 * t - s₁ - s₂)⁻¹) ≤ 2 * (σ - a) * Real.log 2 := by
  rw [← setIntegral_inv_two_mul_sub_sub_eq_intervalIntegral haσ hσt]
  exact setIntegral_inv_two_mul_sub_sub_le haσ hσt

/-! ## Deterministic kernel bounds for the fluctuations (no jump) -/

open scoped ContDiff

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (L13146–13261). The positive-source kernel slice at fixed terminal time is continuous.
-/
theorem continuous_fundamentalSol_terminal_slice
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : ℝ → (Torus2 → E) → Torus2 → E} {T t : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsFundamentalSolOn L T p) (ht : t ≤ T) :
    Continuous (fun z : Ioo (0 : ℝ) t × (Torus2 × Torus2) => p z.1 z.2.1 t z.2.2) := by
  apply (IsOpenQuotientMap.id.prodMap
    (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap)).continuous_comp_iff.mp
  exact hp.1.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_fst |>.prodMk
    ((continuous_fst.comp continuous_snd).prodMk
      (continuous_const.prodMk (continuous_snd.comp continuous_snd))))
    (fun z => ⟨z.1.property.1, z.1.property.2, ht⟩)

/-- Internal (L13146–13261). Restrict a continuous kernel to both points of the noise window. -/
theorem continuous_kernel_on_fluctuation_pair_window {W : Type*} [TopologicalSpace W]
    {a σ t : ℝ} {k : ℝ → Torus2 → Torus2 → W}
    (hk : Continuous (fun z : Ioo (0 : ℝ) t × (Torus2 × Torus2) => k z.1 z.2.1 z.2.2))
    (ha : 0 ≤ a) (hσt : σ < t) :
    let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc a σ
    Continuous (fun z : (D ×ˢ D) ×ˢ (univ : Set Torus2) =>
      k z.1.1.1.1 z.1.1.1.2 z.1.2) ∧
    Continuous (fun z : (D ×ˢ D) ×ˢ (univ : Set Torus2) =>
      k z.1.1.2.1 z.1.1.2.2 z.1.2) := by
  intro D
  constructor
  · exact hk.comp (f := fun z : (D ×ˢ D) ×ˢ (univ : Set Torus2) =>
      (⟨_, ha.trans_lt z.2.1.1.1, z.2.1.1.2.trans_lt hσt⟩, z.1.1.1.2, z.1.2)) (by fun_prop)
  · exact hk.comp (f := fun z : (D ×ˢ D) ×ˢ (univ : Set Torus2) =>
      (⟨_, ha.trans_lt z.2.1.2.1, z.2.1.2.2.trans_lt hσt⟩, z.1.1.2.2, z.1.2)) (by fun_prop)

/-- Integrate a nonnegative kernel using a uniform bound on its spatial integrals. -/
private theorem fluctuation_integral_prod_nonneg_le_const
    {a σ : ℝ} (haσ : a ≤ σ) {f : ℝ × Torus2 → ℝ} {C : ℝ}
    (hm : AEStronglyMeasurable f (volume.restrict (Prod.fst ⁻¹' Ioc a σ)))
    (hf₀ : ∀ z, 0 ≤ f z)
    (hf : ∀ s ∈ Ioc a σ, Integrable (fun y => f (s, y)) ∧ (∫ y, f (s, y)) ≤ C) :
    IntegrableOn f (Prod.fst ⁻¹' Ioc a σ) ∧ (∫ z in Prod.fst ⁻¹' Ioc a σ, f z) ≤ C * (σ - a) := by
  rw [IntegrableOn]
  rw [show (Prod.fst ⁻¹' Ioc a σ : Set (ℝ × Torus2)) = Ioc a σ ×ˢ univ by
    ext z; simp, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hm ⊢
  have hs : ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioc a σ), s ∈ Ioc a σ :=
    ae_restrict_mem measurableSet_Ioc
  have hrow : Integrable (fun s => ∫ y, f (s, y)) (volume.restrict (Ioc a σ)) :=
    (integrable_const C).mono_nonneg hm.integral_prod_right'
      (Filter.Eventually.of_forall fun s => integral_nonneg fun y => hf₀ (s, y))
      (hs.mono fun s hs => (hf s hs).2)
  have hi : Integrable f ((volume.restrict (Ioc a σ)).prod (volume : Measure Torus2)) :=
    (integrable_prod_iff hm).2 ⟨hs.mono fun s hs => (hf s hs).1, by
      simpa only [Real.norm_of_nonneg (hf₀ _)] using hrow⟩
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  calc
    _ ≤ ∫ _s in Ioc a σ, C := integral_mono_ae hrow (integrable_const C)
      (hs.mono fun s hs => (hf s hs).2)
    _ = C * (σ - a) := by simp [Real.volume_real_Ioc_of_le haσ, mul_comm]

/-- Internal (L13151–13156, the Hölder–Young step of `le:cross_term_expansion`, abstract form).
A continuous operator kernel dominated by the flat kernel, `‖k(y, x)‖ ≤ c p(r, x − y)`, satisfies
`∫_y Σ_i |∫_x ⟨ψ(x), k(y, x) e_i⟩ dx|² ≤ c² ‖ψ‖²_{L²}` (the sum is `‖∫_x k(y, x)^* ψ(x)‖²`;
Cauchy–Schwarz against the mass-one weight `p(r, x − y)`, then Fubini with `∫_y p = 1`). -/
theorem integral_sum_sq_integral_inner_le_of_norm_le_torusHeatKernel {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {r c : ℝ}
    (hr : 0 < r) {k : Torus2 → Torus2 → E →L[ℝ] E}
    (hk : Continuous (fun p : Torus2 × Torus2 => k p.1 p.2))
    (hkle : ∀ y x, ‖k y x‖ ≤ c * torusHeatKernel r (x - y)) {ψ : Torus2 → E}
    (hψ : MemLp ψ 2) {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E) :
    Integrable (fun y => ∑ i, (∫ x, inner ℝ (ψ x) (k y x (e i))) ^ 2) ∧
      (∫ y, ∑ i, (∫ x, inner ℝ (ψ x) (k y x (e i))) ^ 2) ≤ c ^ 2 * ∫ x, ‖ψ x‖ ^ 2 := by
  have hc : 0 ≤ c := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hkle 0 0))
      (torusHeatKernel_pos hr _)
  let f (p : Torus2 × Torus2) := torusHeatKernel r (p.2 - p.1)
  let g (p : Torus2 × Torus2) := f p * ‖ψ p.2‖ ^ 2
  let U (p : Torus2 × Torus2) := (k p.1 p.2).adjoint (ψ p.2)
  have hf : Continuous f := (continuous_torusHeatKernel hr).comp (continuous_snd.sub continuous_fst)
  have hf₀ (p : Torus2 × Torus2) : 0 ≤ f p := (torusHeatKernel_pos hr _).le
  obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hψ₂ := (memLp_two_iff_integrable_sq_norm hψ.aestronglyMeasurable).1 hψ
  have hg : Integrable g (volume.prod volume) :=
    (hψ₂.comp_snd (volume : Measure Torus2)).bdd_mul hf.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p => hA p (mem_univ _)))
  have hgi (y : Torus2) : Integrable (fun x => g (y, x)) :=
    hψ₂.bdd_mul (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => hA (y, x) (mem_univ _)))
  have hmass (y : Torus2) : (∫ x, f (y, x)) = 1 := by
    exact (integral_sub_right_eq_self (torusHeatKernel r) y).trans (integral_torusHeatKernel hr)
  have hU (p : Torus2 × Torus2) : ‖U p‖ ≤ c * (f p * ‖ψ p.2‖) := by
    dsimp only [U]
    calc
      _ ≤ ‖(k p.1 p.2).adjoint‖ * ‖ψ p.2‖ := (k p.1 p.2).adjoint.le_opNorm _
      _ ≤ _ := by
        rw [ContinuousLinearMap.adjoint.norm_map, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hkle p.1 p.2) (norm_nonneg _)
  have hrow (y : Torus2) :
      (∑ i, (∫ x, inner ℝ (ψ x) (k y x (e i))) ^ 2) ≤ c ^ 2 * ∫ x, g (y, x) := by
    let w (x : Torus2) := Real.sqrt (f (y, x))
    have hw : Continuous w := Real.continuous_sqrt.comp
      (hf.comp (continuous_const.prodMk continuous_id))
    have hw₂ : MemLp w 2 := (memLp_two_iff_integrable_sq hw.aestronglyMeasurable).2
        ((hw.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
    have hww (x : Torus2) : w x ^ 2 = f (y, x) := Real.sq_sqrt (hf₀ _)
    have hv₂ : MemLp (fun x => w x * ‖ψ x‖) 2 :=
      (memLp_two_iff_integrable_sq (hw.aestronglyMeasurable.mul hψ.aestronglyMeasurable.norm)).2
        (by simpa only [Pi.mul_apply, mul_pow, hww, g] using hgi y)
    have hi : Integrable (fun x => f (y, x) * ‖ψ x‖) := by
      have h := memLp_one_iff_integrable.1 (hw₂.mul hv₂)
      change Integrable (fun x => w x * (w x * ‖ψ x‖)) at h
      simpa only [← mul_assoc, ← pow_two, hww] using h
    have hKm : AEStronglyMeasurable (fun x => k y x) volume :=
      (hk.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have hUi : Integrable (fun x => U (y, x)) :=
      (hi.const_mul c).mono' ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        ((ContinuousLinearMap.adjoint.isometry.continuous.comp_aestronglyMeasurable hKm).prodMk
          hψ.aestronglyMeasurable))
        (Filter.Eventually.of_forall fun x => hU (y, x))
    have hinner (i : ι) : (∫ x, inner ℝ (ψ x) (k y x (e i))) = inner ℝ (e i) (∫ x, U (y, x)) := by
      rw [← integral_inner hUi]
      simp only [U, ContinuousLinearMap.adjoint_inner_right]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => real_inner_comm _ _)
    simp_rw [hinner, e.sum_sq_inner_right]
    have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall fun x => Real.sqrt_nonneg (f (y, x)))
      (Filter.Eventually.of_forall fun x => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (by simpa using hw₂) (by simpa using hv₂)
    have hCS' : (∫ x, f (y, x) * ‖ψ x‖) ≤ Real.sqrt (∫ x, g (y, x)) := by
      change (∫ x, w x * (w x * ‖ψ x‖)) ≤ (∫ x, w x ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) *
          (∫ x, (w x * ‖ψ x‖) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) at hCS
      simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, ← mul_assoc, ← pow_two,
        mul_pow, hww, hmass, Real.sqrt_one, one_mul] at hCS
      exact hCS
    have hb : ‖∫ x, U (y, x)‖ ≤ c * Real.sqrt (∫ x, g (y, x)) := by
      calc
        _ ≤ ∫ x, c * (f (y, x) * ‖ψ x‖) := (norm_integral_le_integral_norm _).trans
            (integral_mono hUi.norm (hi.const_mul c) (fun x => hU (y, x)))
        _ ≤ _ := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left hCS' hc
    calc
      _ ≤ (c * Real.sqrt (∫ x, g (y, x))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt
        (integral_nonneg fun x => mul_nonneg (hf₀ (y, x)) (sq_nonneg _))]
  have hm : AEStronglyMeasurable (fun y => ∑ i, (∫ x, inner ℝ (ψ x) (k y x (e i))) ^ 2) volume := by
    refine Finset.aestronglyMeasurable_fun_sum _ ?_
    intro i _
    have h : AEStronglyMeasurable (fun p : Torus2 × Torus2 =>
        inner ℝ (ψ p.2) (k p.1 p.2 (e i))) (volume.prod volume) :=
      hψ.aestronglyMeasurable.comp_snd.inner (hk.clm_apply continuous_const).aestronglyMeasurable
    exact h.integral_prod_right'.pow 2
  have hmajor := hg.integral_prod_left.const_mul (c ^ 2)
  have hi := hmajor.mono_nonneg hm (Filter.Eventually.of_forall fun _ => by positivity)
    (Filter.Eventually.of_forall hrow)
  refine ⟨hi, (integral_mono hi hmajor hrow).trans_eq ?_⟩
  rw [integral_const_mul, ← integral_prod _ hg, integral_prod_symm _ hg]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [g, f, integral_mul_const]
  simp_rw [show ∀ y : Torus2, torusHeatKernel r (x - y) = torusHeatKernel r (y - x) from
    fun y => (congrArg (torusHeatKernel r) (neg_sub y x).symm).trans (torusHeatKernel_neg hr _)]
  rw [integral_sub_right_eq_self (torusHeatKernel r) x, integral_torusHeatKernel hr, one_mul]

/-- Internal (L13151–13156, `le:cross_term_expansion`, one source time). For `0 < s < t ≤ T`
and `ψ ∈ L²` (in the source `ψ = ∇^k F_B(t)` after integrating by parts),
`∫_y Σ_i |∫_x ⟨ψ(x), 𝔮_B(s, y; t, x) e_i⟩ dx|² ≤ Gr_{[s,t]}² ‖ψ‖²_{L²}`. Corollary of
`integral_sum_sq_integral_inner_le_of_norm_le_torusHeatKernel` with
`norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel`. -/
theorem integral_sum_sq_integral_inner_isCovHeatKernelCurv_le (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (ht : t ≤ T) {ψ : Torus2 → OneFormVal 𝔤} (hψ : MemLp ψ 2) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ (OneFormVal 𝔤)) :
    Integrable (fun y => ∑ i, (∫ x, inner ℝ (ψ x) (q s y t x (e i))) ^ 2) ∧
      (∫ y, ∑ i, (∫ x, inner ℝ (ψ x) (q s y t x (e i))) ^ 2) ≤
        Real.exp (4 * ‖S.bracket.toContinuousBilinearMap‖ *
          ∫ r in s..t, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) * ∫ x, ‖ψ x‖ ^ 2 := by
  have hc : Continuous (fun z : Torus2 × Torus2 => q s z.1 t z.2) :=
    (continuous_fundamentalSol_terminal_slice
    (show IsFundamentalSolOn _ _ _ from hq) ht).comp
      ((continuous_const (y := (⟨s, hs, hst⟩ : Ioo (0 : ℝ) t))).prodMk continuous_id)
  have H := integral_sum_sq_integral_inner_le_of_norm_le_torusHeatKernel (sub_pos.mpr hst)
    hc (Proofs.norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel S hB hq hs hst ht) hψ e
  have hExp (J K : ℝ) : Real.exp (2 * K * J) ^ 2 = Real.exp (4 * K * J) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  simpa only [hExp] using H

/-- Internal (L13146–13261). The spatial supremum of the norm varies continuously on a closed slab.
-/
theorem continuousOn_iSup_norm_torus_slab {W : Type*} [NormedAddCommGroup W]
    {F : ℝ → Torus2 → W} {a t : ℝ}
    (hF : Continuous (fun q : Icc a t × Torus2 => F q.1 q.2)) :
    ContinuousOn (fun r => ⨆ z : Torus2, ‖F r z‖) (Icc a t) ∧
      ∀ r ∈ Icc a t, ∀ z, ‖F r z‖ ≤ ⨆ x : Torus2, ‖F r x‖ := by
  let H : C(Icc a t × Torus2, W) := ⟨_, hF⟩
  have h (r : Icc a t) : ‖H.curry r‖ = ⨆ z : Torus2, ‖F r z‖ :=
    ContinuousMap.norm_eq_iSup_norm (H.curry r)
  refine ⟨?_, fun r hr z => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert H.curry.continuous.norm using 1
    exact funext (fun r => (h r).symm)
  · rw [← h ⟨r, hr⟩]
    exact ContinuousMap.norm_coe_le_norm (H.curry ⟨r, hr⟩) z

/-- Internal (L13146–13261). Each lifted curvature component loses one derivative of the background.
-/
theorem contDiffOn_curvature_component_on_slab (S : YMHSetting n 𝔤 V) {a t : ℝ} (hat : a < t)
    {m : ℕ∞ω}
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (m + 1) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc a t ×ˢ univ)) (i j : Fin 2) :
    ContDiffOn ℝ m (fun z : ℝ × (Fin 2 → ℝ) => curvature S (B z.1) (torusProj z.2) i j)
      (Icc a t ×ˢ univ) := by
  have hc (k : Fin 2) : ContDiffOn ℝ (m + 1) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2) k)
        (Icc a t ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) k).contDiff.comp_contDiffOn hB
  have hp (j k : Fin 2) := contDiffOn_torusPartial_lift (f := fun r x => B r x k) hat (hc k) j
  exact ((hp i j).sub (hp j i)).add ((S.bracket.toContinuousBilinearMap.contDiff.comp_contDiffOn
      ((hc i).of_le (by simp))).clm_apply ((hc j).of_le (by simp)))

/-- Internal (L13146–13261). The curvature is jointly continuous on the time slab and torus. -/
theorem continuous_curvature_on_torus_slab (S : YMHSetting n 𝔤 V) {a t : ℝ} (hat : a < t)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) (Icc a t ×ˢ univ)) :
    Continuous (fun z : Icc a t × Torus2 => curvature S (B z.1) z.2) :=
  continuous_pi fun i => continuous_pi fun j =>
    continuous_torusLift_slab (f := fun r x => curvature S (B r) x i j)
      (contDiffOn_curvature_component_on_slab S hat (m := 0)
        (by simpa only [zero_add] using hB) i j).continuousOn

/-- Internal (L13146–13261). The curvature norm integral decreases as its lower endpoint increases.
-/
theorem intervalIntegral_iSup_curvature_norm_mono_left (S : YMHSetting n 𝔤 V)
    {a s t : ℝ} (has : a ≤ s) (hst : s < t) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) (Icc a t ×ˢ univ)) :
    (∫ r in s..t, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) ≤
      ∫ r in a..t, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖ := by
  have hc := continuous_curvature_on_torus_slab S (has.trans_lt hst) hB
  obtain ⟨hcont, hle⟩ := continuousOn_iSup_norm_torus_slab (F := fun r z => curvature S (B r) z 0 1)
    ((continuous_apply 1).comp ((continuous_apply 0).comp hc))
  exact intervalIntegral.integral_mono_interval has hst.le le_rfl
    ((ae_restrict_mem measurableSet_Ioc).mono fun r hr =>
      (norm_nonneg _).trans (hle r (Ioc_subset_Icc_self hr) 0))
    (hcont.intervalIntegrable_of_Icc (has.trans hst.le))

/-- Internal (L13146–13261). A YM flow on the closed slab restricts to positive times. -/
theorem isYMFlowOn_Ioc_of_Icc (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B) :
    IsYMFlowOn S (Ioc 0 T) B :=
  ⟨hB.1.mono (prod_mono Ioc_subset_Icc_self Subset.rfl),
    fun r hr => hB.2 r (interior_mono Ioc_subset_Icc_self hr)⟩

/-- Pairing a continuous kernel with a measurable datum gives measurable rows. -/
private theorem fluctuation_pairings_aestronglyMeasurable {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {L : ℝ → (Torus2 → E) → Torus2 → E} {T a σ t : ℝ}
    {k : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hk : IsFundamentalSolOn L T k) (ha : 0 ≤ a) (hσt : σ < t) (ht : t ≤ T)
    {ψ : Torus2 → E} (hψ : AEStronglyMeasurable ψ) {ι : Type*} [Fintype ι] (e : ι → E) :
    AEStronglyMeasurable (fun z : ℝ × Torus2 => ∑ i, (∫ x, inner ℝ (ψ x) (k z.1 z.2 t x (e i))) ^ 2)
      (volume.restrict (Prod.fst ⁻¹' Ioc a σ)) := by
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc a σ
  have hD : MeasurableSet D := measurableSet_Ioc.preimage measurable_fst
  have hcont : ContinuousOn (fun z : (ℝ × Torus2) × Torus2 => k z.1.1 z.1.2 t z.2) (D ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let g (z : D ×ˢ (univ : Set Torus2)) : Ioo (0 : ℝ) t × (Torus2 × Torus2) :=
      (⟨z.1.1.1, ha.trans_lt z.2.1.1, z.2.1.2.trans_lt hσt⟩, z.1.1.2, z.1.2)
    have hg : Continuous g := by unfold g; fun_prop
    exact (continuous_fundamentalSol_terminal_slice hk ht).comp hg
  have hK : AEStronglyMeasurable (fun z : (ℝ × Torus2) × Torus2 => k z.1.1 z.1.2 t z.2)
      ((volume.restrict D).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]
    exact hcont.aestronglyMeasurable (hD.prod MeasurableSet.univ)
  refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
  have h : AEStronglyMeasurable (fun z : (ℝ × Torus2) × Torus2 =>
      inner ℝ (ψ z.2) (k z.1.1 z.1.2 t z.2 (e i))) ((volume.restrict D).prod volume) :=
    hψ.comp_snd.inner
      ((ContinuousLinearMap.apply ℝ E (e i)).continuous.comp_aestronglyMeasurable hK)
  exact h.integral_prod_right'.pow 2

/-- Internal (L13146–13156, the kernel bound of `le:cross_term_expansion`, noise window
`(a, σ]`). For a YM flow on `[0, T]`, `0 ≤ a ≤ σ < t ≤ T` and `ψ ∈ L²`,
`∫_{(a,σ] × 𝕋²} Σ_i |∫_x ⟨ψ(x), 𝔮_B(s, y; t, x) e_i⟩ dx|² ≤ Gr_{[a,t]}² (σ − a) ‖ψ‖²_{L²}`:
integrate `integral_sum_sq_integral_inner_isCovHeatKernelCurv_le` over `s` (Tonelli; the
exponent `∫_s^t` increases to `∫_a^t`, the curvature supremum being continuous on `[0, T]`). -/
theorem setIntegral_sum_sq_integral_inner_isCovHeatKernelCurv_le (S : YMHSetting n 𝔤 V)
    {T a σ t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (ha : 0 ≤ a) (haσ : a ≤ σ) (hσt : σ < t)
    (ht : t ≤ T) {ψ : Torus2 → OneFormVal 𝔤} (hψ : MemLp ψ 2) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ (OneFormVal 𝔤)) :
    IntegrableOn (fun z : ℝ × Torus2 => ∑ i, (∫ x, inner ℝ (ψ x) (q z.1 z.2 t x (e i))) ^ 2)
        (Prod.fst ⁻¹' Ioc a σ) ∧
      (∫ z in Prod.fst ⁻¹' Ioc a σ, ∑ i, (∫ x, inner ℝ (ψ x) (q z.1 z.2 t x (e i))) ^ 2) ≤
        Real.exp (4 * ‖S.bracket.toContinuousBilinearMap‖ *
          ∫ r in a..t, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) * (σ - a) *
          ∫ x, ‖ψ x‖ ^ 2 := by
  have hm := fluctuation_pairings_aestronglyMeasurable (show IsFundamentalSolOn _ _ _ from hq)
    ha hσt ht hψ.aestronglyMeasurable (fun i => e i)
  let C := Real.exp (4 * ‖S.bracket.toContinuousBilinearMap‖ *
    ∫ r in a..t, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) * ∫ x, ‖ψ x‖ ^ 2
  have H := fluctuation_integral_prod_nonneg_le_const (C := C) haσ hm (fun z => by positivity) ?_
  · refine ⟨H.1, H.2.trans_eq ?_⟩
    exact mul_right_comm _ _ _
  intro s hs
  have hst := hs.2.trans_lt hσt
  obtain ⟨hi, hle⟩ := integral_sum_sq_integral_inner_isCovHeatKernelCurv_le S
    (isYMFlowOn_Ioc_of_Icc S hB) hq (ha.trans_lt hs.1) hst ht hψ e
  refine ⟨hi, hle.trans ?_⟩
  have hI := intervalIntegral_iSup_curvature_norm_mono_left S hs.1.le hst
    ((hB.1.of_le (by simp)).mono (prod_mono (Icc_subset_Icc ha ht) Subset.rfl))
  dsimp only [C]
  gcongr

/-- Internal (L13169–13181, the kernel bound of `le:phi_cross_term_estimate`, noise window
`(a, σ]`). For the scalar covariant kernel `𝔭_B` of a skew action, a background `C¹` in space on
`(a, t)` and a continuous `Φ` (in the source `Φ = e^{(t−σ)Δ_{B(σ)}} φ̃(σ)`),
`∫_{(a,σ] × 𝕋²} Σ_i |∫_x ⟨|Φ(x)|² Φ(x), 𝔭_B(s, y; t, x) e_i⟩ dx|² ≤ (σ − a) ‖Φ‖⁶_{L⁶}`:
diamagnetic domination `norm_isCovHeatKernel_le_torusHeatKernel_of_skew` (`c = 1`) in
`integral_sum_sq_integral_inner_le_of_norm_le_torusHeatKernel` with `ψ = |Φ|² Φ`, then integrate
over `s`. -/
theorem setIntegral_sum_sq_integral_inner_norm_sq_smul_isCovHeatKernel_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T a σ t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsCovHeatKernel act T B p) (ha : 0 ≤ a) (haσ : a ≤ σ) (hσt : σ < t) (ht : t ≤ T)
    (hB : ∀ r ∈ Ioo a t, ContDiff ℝ 1 (B r ∘ torusProj)) {Φ : Torus2 → E} (hΦ : Continuous Φ)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E) :
    IntegrableOn (fun z : ℝ × Torus2 =>
        ∑ i, (∫ x, inner ℝ (‖Φ x‖ ^ 2 • Φ x) (p z.1 z.2 t x (e i))) ^ 2)
        (Prod.fst ⁻¹' Ioc a σ) ∧
      (∫ z in Prod.fst ⁻¹' Ioc a σ,
          ∑ i, (∫ x, inner ℝ (‖Φ x‖ ^ 2 • Φ x) (p z.1 z.2 t x (e i))) ^ 2) ≤
        (σ - a) * ∫ x, ‖Φ x‖ ^ 6 := by
  let ψ (x : Torus2) := ‖Φ x‖ ^ 2 • Φ x
  have hc : Continuous ψ := (hΦ.norm.pow 2).smul hΦ
  have hψ : MemLp ψ 2 := (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
    ((hc.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
  have hm := fluctuation_pairings_aestronglyMeasurable (show IsFundamentalSolOn _ _ _ from hp)
    ha hσt ht hc.aestronglyMeasurable (fun i => e i)
  suffices H : ∀ s ∈ Ioc a σ, Integrable
      (fun y => ∑ i, (∫ x, inner ℝ (ψ x) (p s y t x (e i))) ^ 2) ∧
      (∫ y, ∑ i, (∫ x, inner ℝ (ψ x) (p s y t x (e i))) ^ 2) ≤
        ∫ x, ‖Φ x‖ ^ 6 by
    obtain ⟨hi, hle⟩ := fluctuation_integral_prod_nonneg_le_const haσ hm (fun _ => by positivity) H
    exact ⟨hi, hle.trans_eq (mul_comm _ _)⟩
  intro s hs
  have hs₀ := ha.trans_lt hs.1
  have hst := hs.2.trans_lt hσt
  have hk : Continuous (fun z : Torus2 × Torus2 => p s z.1 t z.2) :=
    (continuous_fundamentalSol_terminal_slice (show IsFundamentalSolOn _ _ _ from hp) ht).comp
      (continuous_const (y := (⟨s, hs₀, hst⟩ : Ioo (0 : ℝ) t)).prodMk continuous_id)
  have H := integral_sum_sq_integral_inner_le_of_norm_le_torusHeatKernel (c := 1)
    (sub_pos.mpr hst) hk (fun y x => by
      simpa only [one_mul] using Proofs.norm_isCovHeatKernel_le_torusHeatKernel_of_skew
        act hskew hp hs₀ hst ht (fun r hr => hB r ⟨hs.1.trans hr.1, hr.2⟩) y x) hψ e
  have hψnorm (x : Torus2) : ‖ψ x‖ ^ 2 = ‖Φ x‖ ^ 6 := by
    rw [show ψ x = ‖Φ x‖ ^ 2 • Φ x from rfl, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    ring
  simpa only [one_pow, one_mul, hψnorm] using H

/-- Internal (L13208–13261). Two translated mass-one kernels convolve at the sum of their lags. -/
theorem integral_torusHeatKernel_mul_sub_sub {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (y₁ y₂ : Torus2) :
    (∫ x, torusHeatKernel r₁ (x - y₁) * torusHeatKernel r₂ (x - y₂)) =
      torusHeatKernel (r₁ + r₂) (y₁ - y₂) := by
  rw [← integral_add_right_eq_self
    (fun x : Torus2 => torusHeatKernel r₁ (x - y₁) * torusHeatKernel r₂ (x - y₂)) y₁]
  calc
    _ = ∫ x, torusHeatKernel r₁ x * torusHeatKernel r₂ (y₂ - y₁ - x) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [show x + y₁ - y₁ = x by abel,
        show x + y₁ - y₂ = -(y₂ - y₁ - x) by abel, torusHeatKernel_neg hr₂]
    _ = torusHeatKernel (r₁ + r₂) (y₂ - y₁) := integral_torusHeatKernel_mul_sub hr₁ hr₂ _
    _ = _ := by rw [← neg_sub y₁ y₂, torusHeatKernel_neg (add_pos hr₁ hr₂)]

/-- Internal (L13208–13212, the pointwise kernel bound of `le:decay_mechanism_fluctuations`). For
`0 < s₁, s₂ < t ≤ T` and a measurable `F : 𝕋² → 𝔤` with `|F| ≤ M`,
`|∫_x ⟨F(x), [(𝔮_B(s₁, y₁; t, x) v)¹, (𝔮_B(s₂, y₂; t, x) w)²]⟩ dx|
  ≤ ‖[·,·]‖ M Gr_{[s₁,t]} Gr_{[s₂,t]} p(2t − s₁ − s₂, y₁ − y₂) |v| |w|`:
`norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel` on both factors, then the flat
semigroup `integral_torusHeatKernel_mul_sub` (with `p(r, −z) = p(r, z)`) in `x`. -/
theorem abs_integral_inner_bracket_isCovHeatKernelCurv_le (S : YMHSetting n 𝔤 V) {T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) {s₁ s₂ t : ℝ} (hs₁ : 0 < s₁) (hs₁t : s₁ < t)
    (hs₂ : 0 < s₂) (hs₂t : s₂ < t) (ht : t ≤ T) {F : Torus2 → 𝔤} {M : ℝ}
    (hF : AEStronglyMeasurable F) (hFM : ∀ x, ‖F x‖ ≤ M) (y₁ y₂ : Torus2)
    (v w : OneFormVal 𝔤) :
    |∫ x, inner ℝ (F x) (S.bracket ((q s₁ y₁ t x v) 0) ((q s₂ y₂ t x w) 1))| ≤
      ‖S.bracket.toContinuousBilinearMap‖ * M *
        Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
          ∫ r in s₁..t, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) *
        Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
          ∫ r in s₂..t, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) *
        torusHeatKernel (2 * t - s₁ - s₂) (y₁ - y₂) * ‖v‖ * ‖w‖ := by
  let K := ‖S.bracket.toContinuousBilinearMap‖
  let G (s : ℝ) := Real.exp (2 * K * ∫ r in s..t, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖)
  let C := K * M * G s₁ * G s₂ * ‖v‖ * ‖w‖
  let p₁ (x : Torus2) := torusHeatKernel (t - s₁) (x - y₁)
  let p₂ (x : Torus2) := torusHeatKernel (t - s₂) (x - y₂)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hFM 0)
  have h₁ := sub_pos.mpr hs₁t
  have h₂ := sub_pos.mpr hs₂t
  have hc₁ : Continuous p₁ :=
    (continuous_torusHeatKernel h₁).comp (continuous_id.sub continuous_const)
  have hc₂ : Continuous p₂ :=
    (continuous_torusHeatKernel h₂).comp (continuous_id.sub continuous_const)
  have hA := Proofs.norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel S hB hq hs₁ hs₁t ht y₁
  have hB' := Proofs.norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel S hB hq hs₂ hs₂t ht y₂
  have hbound (x : Torus2) : |inner ℝ (F x) (S.bracket ((q s₁ y₁ t x v) 0) ((q s₂ y₂ t x w) 1))| ≤
        C * (p₁ x * p₂ x) := by
    calc
      _ ≤ ‖F x‖ * ‖S.bracket ((q s₁ y₁ t x v) 0) ((q s₂ y₂ t x w) 1)‖ := abs_real_inner_le_norm _ _
      _ ≤ M * (K * ‖(q s₁ y₁ t x v) 0‖ * ‖(q s₂ y₂ t x w) 1‖) := by
        exact mul_le_mul (hFM x) (S.bracket.toContinuousBilinearMap.le_opNorm₂ _ _)
          (norm_nonneg _) hM
      _ ≤ M * (K * (G s₁ * p₁ x * ‖v‖) * (G s₂ * p₂ x * ‖w‖)) := by
        have hv := (PiLp.norm_apply_le _ 0).trans ((q s₁ y₁ t x).le_opNorm v)
        have hw := (PiLp.norm_apply_le _ 1).trans ((q s₂ y₂ t x).le_opNorm w)
        have hv' := hv.trans (mul_le_mul_of_nonneg_right (hA x) (norm_nonneg v))
        have hw' := hw.trans (mul_le_mul_of_nonneg_right (hB' x) (norm_nonneg w))
        have hK : 0 ≤ K := norm_nonneg S.bracket.toContinuousBilinearMap
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_left hv' hK) hw' (norm_nonneg _)
            (mul_nonneg hK ((norm_nonneg _).trans hv'))) hM
      _ = _ := by dsimp only [C]; ring
  have hf : AEStronglyMeasurable
      (fun x => inner ℝ (F x) (S.bracket ((q s₁ y₁ t x v) 0) ((q s₂ y₂ t x w) 1))) volume := by
    have hq' : IsFundamentalSolOn _ _ _ := hq
    have H := continuous_fundamentalSol_terminal_slice hq' ht
    have hq₁ : Continuous (fun x => q s₁ y₁ t x) :=
      H.comp ((continuous_const (y := (⟨s₁, hs₁, hs₁t⟩ : Ioo (0 : ℝ) t))).prodMk
        (continuous_const.prodMk continuous_id))
    have hq₂ : Continuous (fun x => q s₂ y₂ t x) :=
      H.comp ((continuous_const (y := (⟨s₂, hs₂, hs₂t⟩ : Ioo (0 : ℝ) t))).prodMk
        (continuous_const.prodMk continuous_id))
    have hcol₁ := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) 0).continuous.comp
      (hq₁.clm_apply (continuous_const (y := v)))
    have hcol₂ := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) 1).continuous.comp
      (hq₂.clm_apply (continuous_const (y := w)))
    exact hF.inner ((S.bracket.toContinuousBilinearMap.continuous.comp hcol₁).clm_apply
      hcol₂).aestronglyMeasurable
  have hi : Integrable (fun x => C * (p₁ x * p₂ x)) volume :=
    ((hc₁.mul hc₂).const_mul C).integrable_of_hasCompactSupport (.of_compactSpace _)
  calc
    _ ≤ ∫ x, C * (p₁ x * p₂ x) := by
      apply abs_integral_le_integral_abs.trans
      exact integral_mono (hi.mono' hf (Filter.Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs] using hbound x)).abs hi hbound
    _ = _ := by
      rw [integral_const_mul, integral_torusHeatKernel_mul_sub_sub h₁ h₂,
        show t - s₁ + (t - s₂) = 2 * t - s₁ - s₂ by ring]
      dsimp only [C, G, K]
      ring

/-- Bound the flat diagonal up to lag eighteen by splitting at lag two. -/
private theorem fluctuation_diagonal_le :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ 18 → torusHeatKernel (2 * d) 0 ≤ C / d := by
  obtain ⟨C, hC, hsmall⟩ := exists_torusHeatKernel_two_mul_zero_le_div_of_le_two
  have h₄ : (0 : ℝ) < 4 := by norm_num
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_torusHeatKernel h₄).continuousOn
  have hM₀ := (norm_nonneg _).trans (hM (0 : Torus2) (mem_univ _))
  refine ⟨C + 18 * M, by positivity, fun d hd hdmax => ?_⟩
  by_cases hd' : d ≤ 2
  · exact (hsmall d hd hd').trans (div_le_div_of_nonneg_right (by linarith) hd.le)
  have hgap : 0 < 2 * d - 4 := by linarith
  have hlag : 2 * d - 4 + 4 = 2 * d := by ring
  have hc := continuous_torusHeatKernel hgap
  calc
    _ = ∫ z, torusHeatKernel (2 * d - 4) z * torusHeatKernel 4 (0 - z) := by
      rw [integral_torusHeatKernel_mul_sub hgap h₄, hlag]
    _ ≤ ∫ z, torusHeatKernel (2 * d - 4) z * M := by
      apply integral_mono
      · apply (hc.mul ((continuous_torusHeatKernel h₄).comp
          (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        exact .of_compactSpace _
      · exact (hc.mul continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
      · intro z
        exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM _ (mem_univ _)))
          (torusHeatKernel_pos hgap _).le
    _ = M := by rw [integral_mul_const, integral_torusHeatKernel hgap, one_mul]
    _ ≤ (C + 18 * M) / d := (le_div_iff₀ hd).2 (by
      linarith [mul_le_mul_of_nonneg_left hdmax hM₀])

/-- The flat heat kernel is jointly continuous at positive lags. -/
private theorem fluctuation_continuous_heatKernel_pos :
    Continuous (fun z : Ioi (0 : ℝ) × Torus2 => torusHeatKernel z.1 z.2) :=
  continuous_torusLift_slab contDiffOn_torusHeatKernel_lift.continuousOn

/-- Internal (L13213–13222, "squaring and integrating in `y₁, y₂`" plus `e:boundIntegral`).
There is a universal `C` such that for `a ≤ σ < t`, `t − a ≤ 2` and a lag shift `0 ≤ κ ≤ 14`,
`∫_{((a,σ] × 𝕋²)²} p(2t − s₁ − s₂ + κ, y₁ − y₂)² ≤ C (σ − a)`: with
`Λ = 2t − s₁ − s₂ + κ ∈ [2(t − σ), 18]`, the `y₂`-integral is `p(2Λ, 0)`
(`Proofs.integral_torusHeatKernel_sub_sq`), `p(2Λ, 0) ≤ C'/Λ` for `0 < Λ ≤ 18`
(`exists_torusHeatKernel_two_mul_zero_le_div_of_le_two` for `Λ ≤ 2`; for `2 < Λ ≤ 18`,
`p(2Λ, 0) = ∫ p(2Λ − 4, z) p(4, −z) dz ≤ sup p(4, ·)` by `integral_torusHeatKernel_mul_sub`, the
monotonicity used inside that lemma being private), `Λ ≥ 2t − s₁ − s₂`, the `y₁`-integral is
`|𝕋²| = 4π²`, and `setIntegral_inv_two_mul_sub_sub_le` (on `Icc`, a.e. equal to `Ioc`).
`κ = 0` serves `le:decay_mechanism_fluctuations`,
`κ = 14(t − r)` the composed derivative kernel of `le:curl_square_fluctuations`. -/
theorem exists_setIntegral_torusHeatKernel_sq_two_time_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {a σ t κ : ℝ}, a ≤ σ → σ < t → t - a ≤ 2 → 0 ≤ κ → κ ≤ 14 →
      IntegrableOn (fun z : (ℝ × Torus2) × (ℝ × Torus2) =>
          torusHeatKernel (2 * t - z.1.1 - z.2.1 + κ) (z.1.2 - z.2.2) ^ 2)
          ((Prod.fst ⁻¹' Ioc a σ) ×ˢ (Prod.fst ⁻¹' Ioc a σ)) ∧
        (∫ z in (Prod.fst ⁻¹' Ioc a σ) ×ˢ (Prod.fst ⁻¹' Ioc a σ),
          torusHeatKernel (2 * t - z.1.1 - z.2.1 + κ) (z.1.2 - z.2.2) ^ 2) ≤ C * (σ - a) := by
  obtain ⟨C, hC, hdiag⟩ := fluctuation_diagonal_le
  let μ : Measure Torus2 := volume
  let m := μ.real univ
  have hm : 0 < m := by
    exact ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr (NeZero.ne μ)) (measure_ne_top _ _)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨m * C * (2 * Real.log 2), by positivity, ?_⟩
  intro a σ t κ haσ hσt hd hκ hκ'
  let ν := (volume : Measure ℝ).restrict (Ioc a σ)
  let lag (s u : ℝ) := 2 * t - s - u + κ
  let F (z : (ℝ × Torus2) × (ℝ × Torus2)) := torusHeatKernel (lag z.1.1 z.2.1) (z.1.2 - z.2.2) ^ 2
  let G (z : ℝ × ℝ) := torusHeatKernel (2 * lag z.1 z.2) 0
  have hlag {s u : ℝ} (hs : s ≤ σ) (hu : u ≤ σ) : 0 < lag s u := by
    dsimp [lag]; linarith
  let D : Set (ℝ × Torus2) := Icc a σ ×ˢ univ
  have hF : ContinuousOn F (D ×ˢ D) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let p (z : D ×ˢ D) : Ioi (0 : ℝ) × Torus2 :=
      (⟨lag z.1.1.1 z.1.2.1, hlag z.2.1.1.2 z.2.2.1.2⟩, z.1.1.2 - z.1.2.2)
    have hp : Continuous p := by unfold p lag; fun_prop
    exact (fluctuation_continuous_heatKernel_pos.comp hp).pow 2
  have hwindow : (Prod.fst ⁻¹' Ioc a σ : Set (ℝ × Torus2)) = Ioc a σ ×ˢ univ := by
    ext z; simp
  have hmeasure : (volume : Measure (ℝ × Torus2)).restrict (Prod.fst ⁻¹' Ioc a σ) =
      ν.prod μ := by
    rw [hwindow, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
  have hμ : (volume : Measure ((ℝ × Torus2) × (ℝ × Torus2))).restrict
      ((Prod.fst ⁻¹' Ioc a σ) ×ˢ (Prod.fst ⁻¹' Ioc a σ)) = (ν.prod μ).prod (ν.prod μ) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, hmeasure]
  have hi : Integrable F ((ν.prod μ).prod (ν.prod μ)) := by
    rw [← hμ]
    exact (hF.integrableOn_compact ((isCompact_Icc.prod isCompact_univ).prod
      (isCompact_Icc.prod isCompact_univ))).mono_set (by
        rw [hwindow]
        exact prod_mono (prod_mono Ioc_subset_Icc_self Subset.rfl)
          (prod_mono Ioc_subset_Icc_self Subset.rfl))
  have hs : ∀ᵐ s ∂ν, s ∈ Ioc a σ := ae_restrict_mem measurableSet_Ioc
  have hs' : ∀ᵐ z : ℝ × Torus2 ∂ν.prod μ, z.1 ∈ Ioc a σ := (ae_iff.2 (by
      have h := (ae_iff.1 hs)
      change ν {s | s ∉ Ioc a σ} = 0 at h
      rw [show {z : ℝ × Torus2 | z.1 ∉ Ioc a σ} =
        {s | s ∉ Ioc a σ} ×ˢ (univ : Set Torus2) by ext z; simp, Measure.prod_prod, h, zero_mul]))
  have hrow : (fun z : ℝ × Torus2 => ∫ w, F (z, w) ∂ν.prod μ) =ᵐ[ν.prod μ]
      (fun z => ∫ u, G (z.1, u) ∂ν) := by
    filter_upwards [hs', hi.prod_right_ae] with z hz hz'
    rw [integral_prod _ hz']
    apply integral_congr_ae
    filter_upwards [hs] with u hu
    exact Proofs.integral_torusHeatKernel_sub_sq (hlag hz.2 hu.2) z.2
  have hG : IntegrableOn G (Icc a σ ×ˢ Icc a σ) := by
    refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) ?_
    rw [continuousOn_iff_continuous_domRestrict]
    let p (z : Icc a σ ×ˢ Icc a σ) : Ioi (0 : ℝ) × Torus2 :=
      (⟨2 * lag z.1.1 z.1.2, mul_pos (by norm_num) (hlag z.2.1.2 z.2.2.2)⟩, 0)
    exact fluctuation_continuous_heatKernel_pos.comp (show Continuous p by unfold p lag; fun_prop)
  have htime : (volume : Measure (ℝ × ℝ)).restrict (Icc a σ ×ˢ Icc a σ) = ν.prod ν := by
    rw [Measure.volume_eq_prod, ← Measure.restrict_congr_set
      (Measure.set_prod_ae_eq Ioc_ae_eq_Icc Ioc_ae_eq_Icc), ← Measure.prod_restrict]
  rw [IntegrableOn, hμ]
  refine ⟨hi, ?_⟩
  change (∫ z, F z ∂(ν.prod μ).prod (ν.prod μ)) ≤ _
  rw [integral_prod _ hi, integral_congr_ae hrow]
  calc
    _ = m * ∫ z in Icc a σ ×ˢ Icc a σ, G z := by
      have hGi : Integrable G (ν.prod ν) := htime ▸ hG
      rw [show (fun z : ℝ × Torus2 => ∫ u, G (z.1, u) ∂ν) =
        (fun z => (∫ u, G (z.1, u) ∂ν) * (fun _ : Torus2 => (1 : ℝ)) z.2) by simp]
      rw [integral_prod_mul (fun s => ∫ u, G (s, u) ∂ν) (fun _ : Torus2 => (1 : ℝ)),
        integral_const, ← integral_prod _ hGi, htime]
      simp only [smul_eq_mul, mul_one, m]
      exact mul_comm _ _
    _ ≤ m * (C * ∫ z in Icc a σ ×ˢ Icc a σ, (2 * t - z.1 - z.2)⁻¹) := by
      apply mul_le_mul_of_nonneg_left _ hm.le
      rw [← integral_const_mul]
      refine setIntegral_mono_on hG ((integrableOn_inv_two_mul_sub_sub haσ hσt.le).const_mul C)
        (measurableSet_Icc.prod measurableSet_Icc) ?_
      intro z hz
      exact (hdiag _ (hlag hz.1.2 hz.2.2) (by dsimp [lag]; linarith [hz.1.1, hz.2.1])).trans
        (mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith [hz.1.2, hz.2.2])
          (by dsimp [lag]; linarith)) hC.le)
    _ ≤ _ := by
      calc
        _ ≤ m * (C * (2 * (σ - a) * Real.log 2)) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (setIntegral_inv_two_mul_sub_sub_le haσ hσt.le) hC.le) hm.le
        _ = _ := by ring

/-- Internal (L13208–13261). A common majorant bounds a finite double sum of squares. -/
theorem integrable_and_integral_sum_sq_le_of_abs_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {ι : Type*} [Fintype ι] {f : ι → ι → X → ℝ} {g : X → ℝ} {A : ℝ}
    (hf : ∀ i j, AEStronglyMeasurable (f i j) μ)
    (hg : Integrable (fun z => g z ^ 2) μ)
    (hle : ∀ᵐ z ∂μ, ∀ i j, |f i j z| ≤ A * g z) :
    Integrable (fun z => ∑ i, ∑ j, f i j z ^ 2) μ ∧ (∫ z, ∑ i, ∑ j, f i j z ^ 2 ∂μ) ≤
        (Fintype.card ι : ℝ) ^ 2 * A ^ 2 * ∫ z, g z ^ 2 ∂μ := by
  let c := (Fintype.card ι : ℝ) ^ 2 * A ^ 2
  have hbound : ∀ᵐ z ∂μ, (∑ i, ∑ j, f i j z ^ 2) ≤ c * g z ^ 2 := by
    filter_upwards [hle] with z hz
    calc
      _ ≤ ∑ _i : ι, ∑ _j : ι, (A * g z) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        rw [← sq_abs (f i j z)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hz i j) 2
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c]; ring
  have hm := Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ => (hf i j).pow 2
  have hi := (hg.const_mul c).mono_nonneg hm (Filter.Eventually.of_forall fun _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hbound
  exact ⟨hi, (integral_mono_ae hi (hg.const_mul c) hbound).trans_eq (integral_const_mul _ _)⟩

/-- Internal (L13208–13261). Continuity gives measurability on the product restriction. -/
theorem aestronglyMeasurable_on_fluctuation_pair_window_prod {W : Type*} [NormedAddCommGroup W]
    {a σ : ℝ} {f : ((ℝ × Torus2) × (ℝ × Torus2)) × Torus2 → W}
    (hf : ContinuousOn f (((Prod.fst ⁻¹' Ioc a σ) ×ˢ (Prod.fst ⁻¹' Ioc a σ)) ×ˢ univ)) :
    AEStronglyMeasurable f ((volume.restrict
      ((Prod.fst ⁻¹' Ioc a σ) ×ˢ (Prod.fst ⁻¹' Ioc a σ))).prod volume) := by
  rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]
  have hD : MeasurableSet (Prod.fst ⁻¹' Ioc a σ : Set (ℝ × Torus2)) :=
    measurableSet_Ioc.preimage measurable_fst
  let : OpensMeasurableSpace (ℝ × Torus2) := inferInstance
  let : OpensMeasurableSpace ((ℝ × Torus2) × (ℝ × Torus2)) := inferInstance
  exact hf.aestronglyMeasurable ((hD.prod hD).prod MeasurableSet.univ)

/-- Internal (L13194–13222, the second-chaos kernel bound of `le:decay_mechanism_fluctuations`,
noise window `(a, σ]`). For a YM flow on `[0, T]`, `0 ≤ a ≤ σ < t ≤ T`, `t − a ≤ 2` and a
measurable `F` with `|F| ≤ M`, the kernel
`𝒦(s₁, y₁, s₂, y₂)(v ⊗ w) = ∫_x ⟨F(x), [(𝔮_B(s₁, y₁; t, x) v)¹, (𝔮_B(s₂, y₂; t, x) w)²]⟩ dx`
satisfies `‖𝒦‖²_{L²(((a,σ] × 𝕋²)²; HS)} ≤ C |ι|² ‖[·,·]‖² M² Gr_{[a,t]}⁴ (σ − a)`: square
`abs_integral_inner_bracket_isCovHeatKernelCurv_le` (`|e_i| = 1`), bound both exponents by
`∫_a^t`, and apply `exists_setIntegral_torusHeatKernel_sq_two_time_le` with `κ = 0`. -/
theorem exists_setIntegral_sum_sq_integral_inner_bracket_isCovHeatKernelCurv_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {T a σ t M : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
      {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤} {F : Torus2 → 𝔤}
      {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (OneFormVal 𝔤)),
      IsYMFlowOn S (Icc 0 T) B → IsCovHeatKernelCurv S S.bracket T B q →
      0 ≤ a → a ≤ σ → σ < t → t ≤ T → t - a ≤ 2 →
      AEStronglyMeasurable F → (∀ x, ‖F x‖ ≤ M) →
      IntegrableOn (fun z : (ℝ × Torus2) × (ℝ × Torus2) => ∑ i, ∑ j,
          (∫ x, inner ℝ (F x)
            (S.bracket ((q z.1.1 z.1.2 t x (e i)) 0) ((q z.2.1 z.2.2 t x (e j)) 1))) ^ 2)
          ((Prod.fst ⁻¹' Ioc a σ) ×ˢ (Prod.fst ⁻¹' Ioc a σ)) ∧
        (∫ z in (Prod.fst ⁻¹' Ioc a σ) ×ˢ (Prod.fst ⁻¹' Ioc a σ), ∑ i, ∑ j,
          (∫ x, inner ℝ (F x)
            (S.bracket ((q z.1.1 z.1.2 t x (e i)) 0) ((q z.2.1 z.2.2 t x (e j)) 1))) ^ 2) ≤
          C * (Fintype.card ι : ℝ) ^ 2 * ‖S.bracket.toContinuousBilinearMap‖ ^ 2 * M ^ 2 *
            Real.exp (8 * ‖S.bracket.toContinuousBilinearMap‖ *
              ∫ r in a..t, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) * (σ - a) := by
  obtain ⟨C, hC, hheat⟩ := exists_setIntegral_torusHeatKernel_sq_two_time_le
  refine ⟨C, hC, ?_⟩
  intro S T a σ t M B q F ι _ e hB hq ha haσ hσt ht hd hF hFM
  let K := ‖S.bracket.toContinuousBilinearMap‖
  let J (s : ℝ) := ∫ r in s..t, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
  let A := K * M * Real.exp (4 * K * J a)
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc a σ
  let g (z : (ℝ × Torus2) × (ℝ × Torus2)) := torusHeatKernel (2 * t - z.1.1 - z.2.1) (z.1.2 - z.2.2)
  obtain ⟨hg, hgle⟩ := hheat (κ := 0) haσ hσt hd le_rfl (by norm_num)
  simp only [add_zero] at hg hgle
  have hB' := isYMFlowOn_Ioc_of_Icc S hB
  have hI (s : ℝ) (hs : s ∈ Ioc a σ) : J s ≤ J a :=
    intervalIntegral_iSup_curvature_norm_mono_left S hs.1.le (hs.2.trans_lt hσt)
      ((hB.1.of_le (by simp)).mono (prod_mono (Icc_subset_Icc ha ht) Subset.rfl))
  obtain ⟨hQ₁, hQ₂⟩ := continuous_kernel_on_fluctuation_pair_window
    (k := fun s y x => q s y t x) (σ := σ)
    (continuous_fundamentalSol_terminal_slice (show IsFundamentalSolOn _ _ _ from hq) ht)
    ha hσt
  let f (i j : ι) (z : (ℝ × Torus2) × (ℝ × Torus2)) := ∫ x, inner ℝ (F x)
    (S.bracket ((q z.1.1 z.1.2 t x (e i)) 0) ((q z.2.1 z.2.2 t x (e j)) 1))
  have hf (i j : ι) : AEStronglyMeasurable (f i j) (volume.restrict (D ×ˢ D)) := by
    refine AEStronglyMeasurable.integral_prod_right' (ν := (volume : Measure Torus2))
      (f := fun z : ((ℝ × Torus2) × (ℝ × Torus2)) × Torus2 => inner ℝ (F z.2)
        (S.bracket ((q z.1.1.1 z.1.1.2 t z.2 (e i)) 0) ((q z.1.2.1 z.1.2.2 t z.2 (e j)) 1))) ?_
    refine hF.comp_snd.inner (aestronglyMeasurable_on_fluctuation_pair_window_prod ?_)
    rw [continuousOn_iff_continuous_domRestrict]
    exact (S.bracket.toContinuousBilinearMap.continuous.comp
      ((PiLp.proj 2 _ 0 : OneFormVal 𝔤 →L[ℝ] 𝔤).continuous.comp
        (hQ₁.clm_apply continuous_const))).clm_apply
      ((PiLp.proj 2 _ 1 : OneFormVal 𝔤 →L[ℝ] 𝔤).continuous.comp (hQ₂.clm_apply continuous_const))
  have hbound : ∀ᵐ z ∂volume.restrict (D ×ˢ D), ∀ i j, |f i j z| ≤ A * g z := by
    filter_upwards [ae_restrict_mem ((measurableSet_Ioc.preimage measurable_fst).prod
      (measurableSet_Ioc.preimage measurable_fst) : MeasurableSet (D ×ˢ D))] with z hz i j
    have h := abs_integral_inner_bracket_isCovHeatKernelCurv_le S hB' hq
      (ha.trans_lt hz.1.1) (hz.1.2.trans_lt hσt) (ha.trans_lt hz.2.1)
      (hz.2.2.trans_lt hσt) ht hF hFM z.1.2 z.2.2 (e i) (e j)
    simp only [e.norm_eq_one, mul_one] at h
    refine h.trans ?_
    have hM := (norm_nonneg _).trans (hFM 0)
    have hp := (torusHeatKernel_pos (show 0 < 2 * t - z.1.1 - z.2.1 by
      linarith [hz.1.2, hz.2.2]) (z.1.2 - z.2.2)).le
    change K * M * Real.exp (2 * K * J z.1.1) * Real.exp (2 * K * J z.2.1) * g z ≤ _
    rw [mul_assoc (K * M), ← Real.exp_add]
    dsimp only [A]
    gcongr
    linarith [mul_le_mul_of_nonneg_left (hI _ hz.1) (show 0 ≤ 2 * K by positivity),
      mul_le_mul_of_nonneg_left (hI _ hz.2) (show 0 ≤ 2 * K by positivity)]
  obtain ⟨hi, hle⟩ := integrable_and_integral_sum_sq_le_of_abs_le hf hg hbound
  refine ⟨hi, hle.trans ?_⟩
  apply (mul_le_mul_of_nonneg_left hgle (by positivity)).trans_eq
  dsimp only [A, J, K]
  rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
  push_cast
  ring_nf

end YangMillsGlobal
