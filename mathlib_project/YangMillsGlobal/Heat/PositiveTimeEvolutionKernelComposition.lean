/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.PositiveTimeEvolutionKernel
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-! # Uniqueness and composition of continuous fixed-gap kernels -/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace YangMillsGlobal

section IntegralKernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous kernel acts on its datum in the first spatial variable. -/
@[expose] def IsTorusIntegralKernel (S : C(Torus2, E) →L[ℝ] C(Torus2, E))
    (K : C(Torus2 × Torus2, E →L[ℝ] E)) : Prop :=
  ∀ (f : C(Torus2, E)) (x : Torus2), S f x = ∫ y, K (y, x) (f y)

variable [CompleteSpace E]

private noncomputable def torusKernelColumn (K : C(Torus2 × Torus2, E →L[ℝ] E))
    (x : Torus2) (e : E) : C(Torus2, E) :=
  ⟨fun y => K (y, x) e, (K.continuous.comp (continuous_id.prodMk continuous_const)).clm_apply
    continuous_const⟩

private noncomputable def torusPointMollifier {r : ℝ≥0} (hr : (0 : ℝ) < r)
    (y : Torus2) (e : E) : C(Torus2, E) :=
  ⟨fun z => torusHeatKernel r (z - y) • e,
    ((continuous_torusHeatKernel hr).comp (continuous_id.sub continuous_const)).smul
      continuous_const⟩

private theorem integral_torusPointMollifier {r : ℝ≥0} (hr : (0 : ℝ) < r)
    (K : C(Torus2 × Torus2, E →L[ℝ] E)) (y x : Torus2) (e : E) :
    (∫ z, K (z, x) (torusPointMollifier hr y e z)) =
      flatHeatEvolution r (torusKernelColumn K x e) y := by
  rw [flatHeatEvolution_apply_pos_kernel_sub hr]
  apply integral_congr_ae
  filter_upwards with z
  change K (z, x) (torusHeatKernel r (z - y) • e) =
    torusHeatKernel r (y - z) • K (z, x) e
  rw [map_smul, ← neg_sub z y, torusHeatKernel_neg hr]

/-- A continuous spatial kernel is uniquely determined by its action on all
continuous fields. -/
theorem IsTorusIntegralKernel.unique {S : C(Torus2, E) →L[ℝ] C(Torus2, E)}
    {K Q : C(Torus2 × Torus2, E →L[ℝ] E)}
    (hK : IsTorusIntegralKernel S K) (hQ : IsTorusIntegralKernel S Q) : K = Q := by
  apply ContinuousMap.ext
  rintro ⟨y, x⟩
  apply ContinuousLinearMap.ext
  intro e
  let r (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)
  have hr (n : ℕ) : (0 : ℝ) < r n := by
    rw [NNReal.coe_pos]
    exact div_pos zero_lt_one (add_pos_of_nonneg_of_pos zero_le zero_lt_one)
  have hrLim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hLim (J : C(Torus2 × Torus2, E →L[ℝ] E)) :
      Tendsto (fun n => flatHeatEvolution (r n) (torusKernelColumn J x e) y) atTop
        (𝓝 (J (y, x) e)) := by
    let v := torusKernelColumn J x e
    let ev := ContinuousMap.evalCLM (R := ℝ) (M := E) y
    have hv := (continuousAt_flatHeatEvolution_zero v).tendsto.comp hrLim
    have := ev.continuous.continuousAt.tendsto.comp hv
    simpa only [Function.comp_def, ContinuousMap.evalCLM_apply, flatHeatEvolution_zero,
      ContinuousLinearMap.id_apply, ev, v, torusKernelColumn, ContinuousMap.coe_mk] using this
  have hEq (n : ℕ) :
      flatHeatEvolution (r n) (torusKernelColumn K x e) y =
        flatHeatEvolution (r n) (torusKernelColumn Q x e) y := by
    rw [← integral_torusPointMollifier (hr n), ← integral_torusPointMollifier (hr n),
      ← hK (torusPointMollifier (hr n) y e) x, ← hQ (torusPointMollifier (hr n) y e) x]
  exact tendsto_nhds_unique (hLim K) (Tendsto.congr (fun n => (hEq n).symm) (hLim Q))

end IntegralKernel

section KernelComposition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Torus integration is continuous for the uniform norm. -/
theorem continuous_torusFieldIntegral : Continuous (fun f : C(Torus2, E) => ∫ z, f z) := by
  let M : ℝ≥0 := ⟨volume.real (univ : Set Torus2), ENNReal.toReal_nonneg⟩
  apply (LipschitzWith.of_dist_le_mul (K := M)
    (f := fun f : C(Torus2, E) => ∫ z, f z) ?_).continuous
  intro f g
  have hI (u : C(Torus2, E)) : Integrable u volume :=
    u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [dist_eq_norm, ← integral_sub (hI f) (hI g), dist_eq_norm]
  have h (z : Torus2) : ‖f z - g z‖ ≤ ‖f - g‖ := (f - g).norm_coe_le_norm z
  exact (norm_integral_le_of_norm_le_const (Eventually.of_forall h)).trans_eq (mul_comm _ _)

/-- Compose integral kernels by integrating the outgoing operator after the
incoming operator at each intermediate point. -/
@[expose] noncomputable def torusKernelComp
    (outgoing incoming : C(Torus2 × Torus2, E →L[ℝ] E)) :
    C(Torus2 × Torus2, E →L[ℝ] E) := by
  refine ⟨fun p => ∫ z, (outgoing (z, p.2)).comp (incoming (p.1, z)), ?_⟩
  let k : C((Torus2 × Torus2) × Torus2, E →L[ℝ] E) :=
    ⟨fun p => (outgoing (p.2, p.1.2)).comp (incoming (p.1.1, p.2)),
      (outgoing.continuous.comp (continuous_snd.prodMk continuous_fst.snd)).clm_comp
        (incoming.continuous.comp (continuous_fst.fst.prodMk continuous_snd))⟩
  exact continuous_torusFieldIntegral.comp k.curry.continuous

omit [CompleteSpace E] in
theorem torusKernelComp_apply (outgoing incoming : C(Torus2 × Torus2, E →L[ℝ] E))
    (y x : Torus2) :
    torusKernelComp outgoing incoming (y, x) =
      ∫ z, (outgoing (z, x)).comp (incoming (y, z)) := rfl

/-- The integral kernel of a composition is obtained by composing the two
pointwise operators and integrating over the intermediate torus. -/
theorem IsTorusIntegralKernel.comp {S T : C(Torus2, E) →L[ℝ] C(Torus2, E)}
    {K Q : C(Torus2 × Torus2, E →L[ℝ] E)}
    (hQ : IsTorusIntegralKernel T Q) (hK : IsTorusIntegralKernel S K) :
    IsTorusIntegralKernel (T.comp S) (torusKernelComp Q K) := by
  intro f x
  let P (z y : Torus2) : E := Q (z, x) (K (y, z) (f y))
  have hP : Continuous (Function.uncurry P) :=
    (Q.continuous.comp (continuous_fst.prodMk continuous_const)).clm_apply
      ((K.continuous.comp (continuous_snd.prodMk continuous_fst)).clm_apply
        (f.continuous.comp continuous_snd))
  have hFubini : Integrable (Function.uncurry P)
      ((volume : Measure Torus2).prod (volume : Measure Torus2)) :=
    hP.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hOuter (z : Torus2) : Integrable (fun y => K (y, z) (f y)) volume := by
    have h : Continuous (fun y => K (y, z) (f y)) :=
      (K.continuous.comp (continuous_id.prodMk continuous_const)).clm_apply f.continuous
    exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hInner (y : Torus2) : Integrable (fun z => (Q (z, x)).comp (K (y, z))) volume := by
    have h : Continuous (fun z => (Q (z, x)).comp (K (y, z))) :=
      (Q.continuous.comp (continuous_id.prodMk continuous_const)).clm_comp
        (K.continuous.comp (continuous_const.prodMk continuous_id))
    exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    (T.comp S) f x = ∫ z, Q (z, x) (S f z) := hQ (S f) x
    _ = ∫ z, ∫ y, P z y := by
      apply integral_congr_ae
      filter_upwards with z
      rw [hK f z, ← (Q (z, x)).integral_comp_comm (hOuter z)]
    _ = ∫ y, ∫ z, P z y := integral_integral_swap hFubini
    _ = ∫ y, torusKernelComp Q K (y, x) (f y) := by
      apply integral_congr_ae
      filter_upwards with y
      rw [torusKernelComp_apply, ContinuousLinearMap.integral_apply (hInner y)]
      rfl

end KernelComposition

section LiftedEvolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The continuous spatial kernel at a strict positive gap. -/
@[expose] noncomputable def liftedHeatKernel {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) : C(Torus2 × Torus2, E →L[ℝ] E) :=
  Classical.choose (exists_continuous_liftedHeatEndpointKernel hab B c hB hc)

/-- The continuous spatial kernel represents the actual terminal evaluation. -/
theorem isTorusIntegralKernel_liftedHeatKernel {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    IsTorusIntegralKernel (liftedHeatEndpointCLM hab B c
      (fun j => (hB j).of_le (by norm_num)) (hc.of_le (by norm_num)))
      (liftedHeatKernel hab B c hB hc) :=
  Classical.choose_spec (exists_continuous_liftedHeatEndpointKernel hab B c hB hc)

/-- The endpoint evolution has exactly one continuous spatial integral kernel. -/
theorem existsUnique_isTorusIntegralKernel_liftedHeatEndpointCLM {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ∃! K : C(Torus2 × Torus2, E →L[ℝ] E),
      IsTorusIntegralKernel (liftedHeatEndpointCLM hab B c
        (fun j => (hB j).of_le (by norm_num)) (hc.of_le (by norm_num))) K := by
  have hK := isTorusIntegralKernel_liftedHeatKernel hab B c hB hc
  exact ⟨liftedHeatKernel hab B c hB hc, hK, fun _ hQ => hQ.unique hK⟩

/-- The canonical continuous kernels satisfy composition at every strict
intermediate time, with the coefficients restricted to the two actual subslabs. -/
theorem liftedHeatKernel_eq_comp {a m b : ℝ} (ham : a < m) (hmb : m < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    liftedHeatKernel (ham.trans hmb) B c hB hc =
      torusKernelComp
        (liftedHeatKernel hmb B c
          (fun j => (hB j).mono (Set.prod_mono (Icc_subset_Icc ham.le le_rfl) (Subset.rfl)))
          (hc.mono (Set.prod_mono (Icc_subset_Icc ham.le le_rfl) (Subset.rfl))))
        (liftedHeatKernel ham B c
          (fun j => (hB j).mono (Set.prod_mono (Icc_subset_Icc le_rfl hmb.le) (Subset.rfl)))
          (hc.mono (Set.prod_mono (Icc_subset_Icc le_rfl hmb.le) (Subset.rfl)))) := by
  let hB₁ (j : Fin 2) :=
    (hB j).mono (Set.prod_mono (Icc_subset_Icc le_rfl hmb.le) (Subset.rfl))
  let hc₁ := hc.mono (Set.prod_mono (Icc_subset_Icc le_rfl hmb.le) (Subset.rfl))
  let hB₂ (j : Fin 2) :=
    (hB j).mono (Set.prod_mono (Icc_subset_Icc ham.le le_rfl) (Subset.rfl))
  let hc₂ := hc.mono (Set.prod_mono (Icc_subset_Icc ham.le le_rfl) (Subset.rfl))
  have hLeft := isTorusIntegralKernel_liftedHeatKernel ham B c hB₁ hc₁
  have hRight := isTorusIntegralKernel_liftedHeatKernel hmb B c hB₂ hc₂
  have hComp := hRight.comp hLeft
  have hEndpoint := liftedHeatEndpointCLM_comp ham hmb B c
    (fun j => (hB j).of_le (by norm_num)) (hc.of_le (by norm_num))
  rw [hEndpoint] at hComp
  exact (isTorusIntegralKernel_liftedHeatKernel (ham.trans hmb) B c hB hc).unique hComp

end LiftedEvolution

end YangMillsGlobal

end
