/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagation
import YangMillsGlobal.Gauge.TestDualLinearMap
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Linearity of covariant heat propagation

The datum and solution of the covariant heat propagator (`Yang-Mills_Global.tex` L6229–6243)
can be combined linearly. This supplies the propagation identities for the §8.2 linear blocks
(L7904–7914).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal.Proofs

section Trace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem propagation_integrable_of_contDiff_lift {f : Torus2 → E} {m : ℕ∞ω}
    (hf : ContDiff ℝ m (f ∘ torusProj)) : Integrable f :=
  integrable_of_continuous_torus (continuous_of_continuous_comp_torusProj hf.continuous)

variable [CompleteSpace E]

private theorem propagation_tendsto_negHolderNorm_sub {ι : Type*} {l : Filter ι}
    {α : ℝ} (hα : α < 0) {u v : ι → TestDual E}
    (hu : ∀ᶠ i in l, IsDistribution (u i)) (hv : ∀ᶠ i in l, IsDistribution (v i))
    (hU : Tendsto (fun i => negHolderNorm α (u i)) l (𝓝 0))
    (hV : Tendsto (fun i => negHolderNorm α (v i)) l (𝓝 0)) :
    Tendsto (fun i => negHolderNorm α (u i - v i)) l (𝓝 0) := by
  have hSum := hU.add hV
  rw [zero_add] at hSum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [hu, hv] with i hui hvi
  rw [sub_eq_add_neg]
  exact (negHolderNorm_add_le_of_isDistribution hα hui hvi.neg).trans_eq
    (by rw [negHolderNorm_neg])

private theorem propagation_contNegHolderOn_sub {α : ℝ} (hα : α < 0) {I : Set ℝ}
    {U V : ℝ → TestDual E} (hU : IsContNegHolderOn α I U) (hV : IsContNegHolderOn α I V) :
    IsContNegHolderOn α I (U - V) := by
  constructor
  · intro t ht
    obtain ⟨hu, f, a, ha, hA⟩ := hU.1 t ht
    obtain ⟨hv, g, b, hb, hB⟩ := hV.1 t ht
    have hfa n := propagation_integrable_of_contDiff_lift (ha n).1
    have hgb n := propagation_integrable_of_contDiff_lift (hb n).1
    refine ⟨hu.sub hv, f - g, a - b, fun n =>
      ⟨(ha n).1.sub (hb n).1, (ha n).2.sub (hb n).2 (hfa n) (hgb n)⟩, ?_⟩
    have h := propagation_tendsto_negHolderNorm_sub hα
      (.of_forall fun n => hu.sub ((ha n).2.isDistribution (hfa n)))
      (.of_forall fun n => hv.sub ((hb n).2.isDistribution (hgb n))) hA hB
    convert h using 1
    funext n
    exact congrArg (negHolderNorm α) (sub_sub_sub_comm (U t) (V t) (a n) (b n))
  · intro t ht
    have hDU : ∀ᶠ s in 𝓝[I] t, IsDistribution (U s - U t) :=
      eventually_mem_nhdsWithin.mono fun s hs => (hU.1 s hs).1.sub (hU.1 t ht).1
    have hDV : ∀ᶠ s in 𝓝[I] t, IsDistribution (V s - V t) :=
      eventually_mem_nhdsWithin.mono fun s hs => (hV.1 s hs).1.sub (hV.1 t ht).1
    have h := propagation_tendsto_negHolderNorm_sub hα hDU hDV (hU.2 t ht) (hV.2 t ht)
    convert h using 1
    funext s
    exact congrArg (negHolderNorm α) (sub_sub_sub_comm (U s) (V s) (U t) (V t))

private theorem propagation_contNegHolderOn_mapCLM (A : E →L[ℝ] E)
    {α : ℝ} (hα : α < 0) {I : Set ℝ} {U : ℝ → TestDual E} (hU : IsContNegHolderOn α I U) :
    IsContNegHolderOn α I (fun t => testDualMapCLM A (U t)) := by
  have hlim {ι : Type} {l : Filter ι} {u : ι → TestDual E}
      (hu : ∀ᶠ i in l, IsDistribution (u i))
      (h : Tendsto (fun i => negHolderNorm α (u i)) l (𝓝 0)) :
      Tendsto (fun i => negHolderNorm α (testDualMapCLM A (u i))) l (𝓝 0) := by
    have hBound : Tendsto (fun i => ENNReal.ofReal ‖A‖ * negHolderNorm α (u i)) l (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBound
      (.of_forall fun _ => zero_le) ?_
    exact hu.mono fun _ hi => negHolderNorm_testDualMapCLM_le A hα hi
  constructor
  · intro t ht
    obtain ⟨hu, f, v, hv, hV⟩ := hU.1 t ht
    have hf n := propagation_integrable_of_contDiff_lift (hv n).1
    refine ⟨hu.mapCLM A, fun n x => A (f n x), fun n => testDualMapCLM A (v n),
      fun n => ⟨A.contDiff.comp (hv n).1, (hv n).2.mapCLM A (hf n)⟩, ?_⟩
    simpa only [testDualMapCLM_sub] using
      hlim (.of_forall fun n => hu.sub ((hv n).2.isDistribution (hf n))) hV
  · intro t ht
    have hDist : ∀ᶠ s in 𝓝[I] t, IsDistribution (U s - U t) :=
      eventually_mem_nhdsWithin.mono fun s hs => (hU.1 s hs).1.sub (hU.1 t ht).1
    simpa only [testDualMapCLM_sub] using hlim hDist (hU.2 t ht)

end Trace

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem propagation_covD_smul (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔤) (j : Fin 2) (c : ℝ) (u : Torus2 → E) :
    covD act A j (c • u) = c • covD act A j u := by
  funext x
  simp only [covD, torusPartial, Pi.smul_apply, deriv_fun_const_smul_field, map_smul, smul_add]

omit [FiniteDimensional ℝ E] in
private theorem propagation_covLap_smul (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔤) (c : ℝ) (u : Torus2 → E) (x : Torus2) :
    covLap act A (c • u) x = c • covLap act A u x := by
  simp only [covLap, propagation_covD_smul, Pi.smul_apply, Finset.smul_sum]

/-- Internal (L6229–6243). The zero datum propagates to the zero solution. -/
theorem isCovHeatPropagation_zero (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {κ T : ℝ} (hκ : 0 < κ)
    (B : ℝ → Torus2 → OneFormVal 𝔤) :
    IsCovHeatPropagation act κ T B 0 (fun _ _ => 0) := by
  have hRep : IsRepresentedBy (0 : TestDual E) (0 : C(Torus2, E)) := by
    intro φ
    simp
  have hNorm : negHolderNorm (-κ) (0 : TestDual E) = 0 := le_antisymm
    (by simpa using hRep.negHolderNorm_le (neg_lt_zero.mpr hκ) (0 : C(Torus2, E))) zero_le
  have hLim {ι : Type} (l : Filter ι) :
      Tendsto (fun _ => negHolderNorm (-κ) ((0 : TestDual E) - 0)) l (𝓝 0) := by
    simpa only [sub_zero, hNorm] using (tendsto_const_nhds (x := (0 : ℝ≥0∞)) (f := l))
  have hTrace : IsContNegHolderOn (-κ) (Icc 0 T) (fun _ => (0 : TestDual E)) := by
    refine ⟨fun _ _ => ⟨hRep.isDistribution (integrable_zero Torus2 E volume),
      fun _ _ => 0, fun _ => 0,
      fun _ => ⟨contDiff_const, hRep⟩, hLim atTop⟩, fun _ _ => hLim _⟩
  change IsPropagationFrom (fun t => covLap act (B t)) κ T 0 (fun _ _ => 0)
  refine ⟨⟨contDiffOn_const, fun t _ x => ?_⟩, ⟨fun _ => 0, hTrace, rfl, fun _ _ => hRep⟩,
    ⟨0, fun _ _ _ => by simp⟩⟩
  change HasDerivAt (fun _ : ℝ => (0 : E)) (covLap act (B t) (0 : Torus2 → E) x) t
  have hLap := propagation_covLap_smul act (B t) 0 (0 : Torus2 → E) x
  simp only [zero_smul] at hLap
  rw [hLap]
  exact hasDerivAt_const t (0 : E)

/-- Internal (L6229–6243). Propagations scale. -/
theorem IsCovHeatPropagation.smul {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {κ T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {v₀ : TestDual E} {v : ℝ → Torus2 → E}
    (hκ : 0 < κ) (c : ℝ) (hv : IsCovHeatPropagation act κ T B v₀ v) :
    IsCovHeatPropagation act κ T B (c • v₀) (c • v) := by
  obtain ⟨hv, ⟨V, hV, hV₀, hRep⟩, C, hC⟩ := hv
  let A : E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ c
  have hA (u : TestDual E) : testDualMapCLM A u = c • u := rfl
  have hAx (x : E) : A x = c • x := rfl
  refine ⟨⟨hv.1.const_smul c, fun t ht x => ?_⟩,
    ⟨fun t => c • V t, ?_, by simp only [hV₀], fun t ht => ?_⟩,
    ⟨‖c‖ * C, fun t ht x => ?_⟩⟩
  · change HasDerivAt (fun r => c • v r x) (covLap act (B t) (c • v t) x) t
    rw [propagation_covLap_smul]
    exact (hv.2 t ht x).const_smul c
  · simpa only [hA] using propagation_contNegHolderOn_mapCLM A (neg_lt_zero.mpr hκ) hV
  · have hInt := propagation_integrable_of_contDiff_lift (contDiff_torusLift_slice hv.1 ht)
    change IsRepresentedBy (c • V t) (fun x => c • v t x)
    simpa only [hA, hAx] using (hRep t ht).mapCLM A hInt
  · change t ^ (κ / 2) * ‖c • v t x‖ ≤ ‖c‖ * C
    rw [norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hC t ht x) (norm_nonneg c)

variable [FiniteDimensional ℝ 𝔤]

/-- Internal (L6229–6243). Propagations subtract, on a background with smooth positive-time
slices. -/
theorem IsCovHeatPropagation.sub {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {κ T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {v₀ w₀ : TestDual E} {v w : ℝ → Torus2 → E}
    (hκ : 0 < κ) (hB : ∀ t ∈ Set.Ioc 0 T, ContDiff ℝ (⊤ : ℕ∞) (B t ∘ torusProj))
    (hv : IsCovHeatPropagation act κ T B v₀ v) (hw : IsCovHeatPropagation act κ T B w₀ w) :
    IsCovHeatPropagation act κ T B (v₀ - w₀) (v - w) := by
  obtain ⟨hv, ⟨V, hV, hV₀, hRepV⟩, C, hC⟩ := hv
  obtain ⟨hw, ⟨W, hW, hW₀, hRepW⟩, D, hD⟩ := hw
  refine ⟨⟨hv.1.sub hw.1, fun t ht x => ?_⟩,
    ⟨fun t => V t - W t, propagation_contNegHolderOn_sub (neg_lt_zero.mpr hκ) hV hW,
      by simp only [hV₀, hW₀], fun t ht => ?_⟩, ⟨C + D, fun t ht x => ?_⟩⟩
  · have ht' := interior_subset ht
    have hLap := covLap_sub_of_contDiff act ((hB t ht').of_le (by simp))
      ((contDiff_torusLift_slice hv.1 ht').of_le (by simp))
      ((contDiff_torusLift_slice hw.1 ht').of_le (by simp))
    change HasDerivAt (fun r => v r x - w r x) (covLap act (B t) (v t - w t) x) t
    rw [hLap]
    exact (hv.2 t ht x).sub (hw.2 t ht x)
  · exact (hRepV t ht).sub (hRepW t ht)
      (propagation_integrable_of_contDiff_lift (contDiff_torusLift_slice hv.1 ht))
      (propagation_integrable_of_contDiff_lift (contDiff_torusLift_slice hw.1 ht))
  · change t ^ (κ / 2) * ‖v t x - w t x‖ ≤ C + D
    calc
      _ ≤ t ^ (κ / 2) * (‖v t x‖ + ‖w t x‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.rpow_nonneg ht.1.le _)
      _ = t ^ (κ / 2) * ‖v t x‖ + t ^ (κ / 2) * ‖w t x‖ := mul_add _ _ _
      _ ≤ _ := add_le_add (hC t ht x) (hD t ht x)

/-- Internal (L6229–6243). Propagations add, on a background with smooth positive-time slices. -/
theorem IsCovHeatPropagation.add {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {κ T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {v₀ w₀ : TestDual E} {v w : ℝ → Torus2 → E}
    (hκ : 0 < κ) (hB : ∀ t ∈ Set.Ioc 0 T, ContDiff ℝ (⊤ : ℕ∞) (B t ∘ torusProj))
    (hv : IsCovHeatPropagation act κ T B v₀ v) (hw : IsCovHeatPropagation act κ T B w₀ w) :
    IsCovHeatPropagation act κ T B (v₀ + w₀) (v + w) := by
  have hw' : IsCovHeatPropagation act κ T B (-w₀) (-w) := by
    simpa only [neg_one_smul] using IsCovHeatPropagation.smul hκ (-1) hw
  simpa only [sub_neg_eq_add] using IsCovHeatPropagation.sub hκ hB hv hw'

end YangMillsGlobal.Proofs

end
