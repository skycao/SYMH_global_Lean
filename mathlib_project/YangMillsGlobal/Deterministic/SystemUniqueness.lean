/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Deterministic.System

import Mathlib.MeasureTheory.Measure.OpenPos
import YangMillsGlobal.Deterministic.ConnectionCorrectionJets
import YangMillsGlobal.Deterministic.SystemFlatTrace
import YangMillsGlobal.Deterministic.SystemRestriction
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Heat.CurvatureKernelWordEvolution
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.IteratedCovariantKernelGradients
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.RoughCoefficientBounds
import YangMillsGlobal.SYMHEps.CoefficientGrowth
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.Gauge.ChartSmoothBootstrap

/-! # Short-prefix estimates for differences of deterministic solutions

The common traces of the system at L6706–6711 of `Yang-Mills_Global.tex` give a
short-prefix difference estimate in the first two word orders of L6828–6835.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal TensorProduct Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private abbrev SmoothOnPrefix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (u : ℝ → Torus2 → E) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
    (Ioc 0 T ×ˢ univ)

section Flat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem classical_mono_prefix {L : ℝ → (Torus2 → E) → Torus2 → E}
    {u : ℝ → Torus2 → E} {t T : ℝ} (ht : t ≤ T)
    (hu : IsClassicalSolOn L (Ioc 0 T) u) : IsClassicalSolOn L (Ioc 0 t) u :=
  ⟨hu.1.mono (prod_mono (Ioc_subset_Ioc_right ht) Subset.rfl),
    fun s hs => hu.2 s (interior_mono (Ioc_subset_Ioc_right ht) hs)⟩

private theorem weakTrace_mono_prefix {u : ℝ → Torus2 → E} {v : TestDual E} {t T : ℝ}
    (ht : t ≤ T) (hu : HasWeakInitialTrace T u v) : HasWeakInitialTrace t u v :=
  fun φ => (hu φ).mono_left (nhdsWithin_mono 0 (Ioc_subset_Ioc_right ht))

private theorem continuousOn_positive_slabs {F : Type*} [TopologicalSpace F] {T : ℝ}
    {f : ℝ × (Fin 2 → ℝ) → F}
    (hf : ∀ a, 0 < a → a < T → ContinuousOn f (Icc a T ×ˢ univ)) :
    ContinuousOn f (Ioc 0 T ×ˢ univ) := by
  apply continuousOn_of_locally_continuousOn
  intro z hz
  have ha := half_lt_self hz.1.1
  refine ⟨Ioi (z.1 / 2) ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨ha, mem_univ _⟩, ?_⟩
  exact (hf _ (half_pos hz.1.1) (ha.trans_le hz.1.2)).mono
    (fun _ h => ⟨⟨h.2.1.le, h.1.1.2⟩, h.1.2⟩)

private theorem torusPartial_sub_prefix {u v : Torus2 → E}
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) (hv : ContDiff ℝ 1 (v ∘ torusProj))
    (j : Fin 2) : torusPartial j (u - v) = torusPartial j u - torusPartial j v := by
  funext x
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hU := hu.differentiable (by simp) y
  have hV := hv.differentiable (by simp) y
  have h := hU.hasFDerivAt.sub hV.hasFDerivAt
  change HasFDerivAt ((u - v) ∘ torusProj) _ y at h
  change torusPartial j (u - v) (torusProj y) =
    torusPartial j u (torusProj y) - torusPartial j v (torusProj y)
  rw [torusPartial_torusProj h.differentiableAt, torusPartial_torusProj hU,
    torusPartial_torusProj hV, h.fderiv]
  rfl

private theorem contDiff_torusPartial_prefix {u : Torus2 → E}
    (hu : ContDiff ℝ 2 (u ∘ torusProj)) (j : Fin 2) :
    ContDiff ℝ 1 (torusPartial j u ∘ torusProj) := by
  have hd := hu.fderiv_right (m := 1) (by norm_num)
  have heq : torusPartial j u ∘ torusProj =
      (ContinuousLinearMap.apply ℝ E (Pi.single j 1)) ∘ fderiv ℝ (u ∘ torusProj) :=
    funext fun y => torusPartial_torusProj (hu.differentiable (by norm_num) y) j
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ E (Pi.single j 1)).contDiff.comp hd

private theorem flat_classical_sub {T : ℝ} {u v F G : ℝ → Torus2 → E}
    (hu : IsClassicalSolOn (fun t f x =>
      (∑ j : Fin 2, torusPartial j (torusPartial j f) x) + F t x) (Ioc 0 T) u)
    (hv : IsClassicalSolOn (fun t f x =>
      (∑ j : Fin 2, torusPartial j (torusPartial j f) x) + G t x) (Ioc 0 T) v) :
    IsClassicalSolOn (fun t f x =>
      (∑ j : Fin 2, torusPartial j (torusPartial j f) x) + (F - G) t x)
      (Ioc 0 T) (u - v) := by
  refine ⟨hu.1.sub hv.1, fun t ht x => ?_⟩
  have ht' := interior_subset ht
  have hU := contDiff_torusLift_slice hu.1 ht'
  have hV := contDiff_torusLift_slice hv.1 ht'
  have hJ (j : Fin 2) : torusPartial j (torusPartial j ((u - v) t)) x =
      torusPartial j (torusPartial j (u t)) x - torusPartial j (torusPartial j (v t)) x := by
    change torusPartial j (torusPartial j (u t - v t)) x = _
    rw [torusPartial_sub_prefix (hU.of_le (by simp)) (hV.of_le (by simp)),
      torusPartial_sub_prefix
        (contDiff_torusPartial_prefix (hU.of_le (by simp)) j)
        (contDiff_torusPartial_prefix (hV.of_le (by simp)) j)]
    rfl
  change HasDerivAt (fun r => u r x - v r x)
    ((∑ j, torusPartial j (torusPartial j ((u - v) t)) x) + (F t x - G t x)) t
  simp only [hJ, Finset.sum_sub_distrib]
  rw [sub_add_sub_comm]
  exact (hu.2 t ht x).sub (hv.2 t ht x)

private theorem weakTrace_sub_prefix {T : ℝ} {u v : ℝ → Torus2 → E} {u₀ v₀ : TestDual E}
    (hu : HasWeakInitialTrace T u u₀) (hv : HasWeakInitialTrace T v v₀)
    (hU : SmoothOnPrefix T u) (hV : SmoothOnPrefix T v) :
    HasWeakInitialTrace T (u - v) (u₀ - v₀) := by
  intro φ
  have hInt {f : ℝ → Torus2 → E} (hf : SmoothOnPrefix T f) {t : ℝ} (ht : t ∈ Ioc 0 T) :
      Integrable (fun x => (φ : Torus2 → ℝ) x • f t x) :=
    ((continuous_testFunction φ).smul (continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice hf ht).continuous)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  refine ((hu φ).sub (hv φ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simpa only [Pi.sub_apply, smul_sub] using
    (integral_sub (hInt hU ht) (hInt hV ht)).symm

private theorem weakTrace_of_uniform_prefix {T : ℝ} {u : ℝ → Torus2 → E}
    (hu : HasUniformZeroInitialTrace T u) : HasWeakInitialTrace T u (0 : TestDual E) := by
  intro φ
  let P (t : ℝ) := ⨆ x : Torus2, ‖u t x‖ₑ
  have hP : Tendsto P (𝓝[Ioc 0 T] 0) (𝓝 0) := hu
  have hR := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hP
  change Tendsto (fun t => (P t).toReal) _ (𝓝 0) at hR
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_testFunction φ).continuousOn
  have hφ (x : Torus2) : ‖(φ : Torus2 → ℝ) x‖ ≤ M := hM x (mem_univ x)
  have hM₀ := (norm_nonneg _).trans (hφ 0)
  change Tendsto (fun t => ∫ x, (φ : Torus2 → ℝ) x • u t x) _ (𝓝 0)
  refine squeeze_zero_norm' ?_ (by
    simpa only [mul_zero] using hR.const_mul (M * (volume (univ : Set Torus2)).toReal))
  · filter_upwards [(tendsto_order.1 hP).2 1 (by simp)] with t ht
    have hfin : P t ≠ ⊤ := (ht.trans ENNReal.one_lt_top).ne
    have hpt (x : Torus2) : ‖u t x‖ ≤ (P t).toReal := by
      apply (ENNReal.ofReal_le_iff_le_toReal hfin).mp
      rw [ofReal_norm]
      exact le_iSup (fun y => ‖u t y‖ₑ) x
    calc
      _ ≤ (M * (P t).toReal) * (volume (univ : Set Torus2)).toReal :=
        norm_integral_le_of_norm_le_const (ae_of_all _ fun x => by
          rw [norm_smul]
          exact mul_le_mul (hφ x) (hpt x) (norm_nonneg _) hM₀)
      _ = _ := by ring

end Flat

private theorem unweight_prefix {s a z M : ℝ} (hs : 0 < s) (h : s ^ a * z ≤ M) :
    z ≤ M * s ^ (-a) := by
  rw [Real.rpow_neg hs.le, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hs _)).mpr (by rwa [mul_comm])

section Norms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem mixedTop_eq_prefix_sup {T : ℝ} (hT : 0 < T) {f : ℝ → Torus2 → E}
    (hf : Continuous (fun q : Ioc 0 T × Torus2 => f q.1 q.2)) :
    eLpNorm (fun s => eLpNorm (f s) ⊤ volume) ⊤ (volume.restrict (Ioc 0 T)) =
      ⨆ (s ∈ Ioc 0 T) (x : Torus2), ‖f s x‖ₑ := by
  let F : C(Ioc 0 T × Torus2, E) := ⟨_, hf⟩
  let inner (s : ℝ) := eLpNorm (f s) ⊤ volume
  have hspace (s : ℝ) (hs : s ∈ Ioc 0 T) : inner s = ⨆ x : Torus2, ‖f s x‖ₑ := by
    have hc : Continuous (f s) := (F.curry ⟨s, hs⟩).continuous
    change eLpNorm (f s) ⊤ volume = _
    rw [eLpNorm_exponent_top hc.aestronglyMeasurable]
    refine le_antisymm (eLpNormEssSup_le_of_ae_enorm_bound (ae_of_all _ (le_iSup _))) ?_
    refine iSup_le fun x => ?_
    let c := eLpNormEssSup (f s) volume
    have heq : (fun y => min ‖f s y‖ₑ c) =ᵐ[volume] (fun y => ‖f s y‖ₑ) :=
      (ae_le_eLpNormEssSup (f := f s)).mono fun _ hy => min_eq_left hy
    exact min_eq_left_iff.mp (congrFun
      ((Continuous.ae_eq_iff_eq volume (hc.enorm.min continuous_const) hc.enorm).mp heq) x)
  have htime : ContinuousOn inner (Ioc 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_enorm.comp F.curry.continuous).congr fun s => by
      change ‖F.curry s‖ₑ = inner s
      rw [ContinuousMap.enorm_eq_iSup_enorm, hspace s s.property]
      rfl
  change eLpNorm inner ⊤ _ = _
  rw [eLpNorm_exponent_top (htime.aestronglyMeasurable measurableSet_Ioc)]
  refine le_antisymm (eLpNormEssSup_le_of_ae_enorm_bound ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [enorm_eq_self, hspace s hs]
    exact le_iSup_of_le s (le_iSup_of_le hs le_rfl)
  · refine iSup_le fun s => iSup_le fun hs => ?_
    rw [← hspace s hs]
    let c := eLpNormEssSup inner (volume.restrict (Ioc 0 T))
    have heq : (fun r => min (inner r) c) =ᵐ[volume.restrict (Ioc 0 T)] inner :=
      (ae_le_eLpNormEssSup (f := inner)).mono fun _ hr => min_eq_left (by simpa using hr)
    have hd : Ioc (0 : ℝ) T ⊆ closure (interior (Ioc 0 T)) := by
      rw [interior_Ioc, closure_Ioo hT.ne]
      exact Ioc_subset_Icc_self
    exact min_eq_left_iff.mp
      (Measure.eqOn_of_ae_eq heq (htime.inf continuousOn_const) htime hd hs)

private noncomputable abbrev firstJetMixed (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T a : ℝ) (u : ℝ → Torus2 → E) : ℝ≥0∞ :=
  ∑ j : Fin 2, weightedDerivativeMixedNorm act B T ⊤ ⊤
    (fun s => s ^ ((((j : ℕ) : ℝ) + a) / 2)) u j

private theorem firstJetMixed_eq_sup (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {T a : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → E}
    (hT : 0 < T) (hB : SmoothOnPrefix T B) (hu : SmoothOnPrefix T u) :
    firstJetMixed act B T a u =
      (⨆ (s ∈ Ioc 0 T) (x : Torus2), ENNReal.ofReal (s ^ (a / 2) * ‖u s x‖)) +
      ((⨆ (s ∈ Ioc 0 T) (x : Torus2), ENNReal.ofReal
          (s ^ ((1 + a) / 2) * ‖covD act (B s) 0 (u s) x‖)) +
       (⨆ (s ∈ Ioc 0 T) (x : Torus2), ENNReal.ofReal
          (s ^ ((1 + a) / 2) * ‖covD act (B s) 1 (u s) x‖))) := by
  have hword (b : ℝ) (w : List (Fin 2)) :
      weightedWordMixedNorm act B T ⊤ ⊤ (fun s => s ^ b) u w =
        ⨆ (s ∈ Ioc 0 T) (x : Torus2), ENNReal.ofReal
          (s ^ b * ‖covariantDerivativeWord act (B s) (u s) w x‖) := by
    have hc : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) =>
        covariantDerivativeWord act (B z.1) (u z.1) w (torusProj z.2))
        (Ioc 0 T ×ˢ univ) := by
      apply continuousOn_positive_slabs
      intro a ha haT
      have hsub : Icc a T ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
        prod_mono (fun _ hs => ⟨ha.trans_le hs.1, hs.2⟩) Subset.rfl
      exact (contDiffOn_covariantDerivativeWord act haT (hB.mono hsub)
        (hu.mono hsub) w).continuousOn
    have hw : Continuous (fun q : Ioc 0 T × Torus2 =>
        (q.1 : ℝ) ^ b • covariantDerivativeWord act (B q.1) (u q.1) w q.2) :=
      ((continuous_subtype_val.comp continuous_fst).rpow_const
        (fun q => Or.inl q.1.2.1.ne')).smul
          (continuous_torusLift_slab (f := fun s x =>
            covariantDerivativeWord act (B s) (u s) w x) hc)
    unfold weightedWordMixedNorm
    rw [mixedTop_eq_prefix_sup hT hw]
    refine iSup_congr fun s => iSup_congr fun hs => iSup_congr fun x => ?_
    rw [← ofReal_norm, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
  simp only [firstJetMixed, Fin.sum_univ_two, weightedDerivativeMixedNorm, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, covariantDerivativeWords,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [hword, hword, hword]
  simp [covariantDerivativeWord]

private theorem firstJetMixed_le_of_pointwise (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {T a M : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → E}
    (hT : 0 < T) (hB : SmoothOnPrefix T B) (hu : SmoothOnPrefix T u)
    (hM : 0 ≤ M)
    (h : ∀ s ∈ Ioc 0 T, ∀ x, s ^ (a / 2) * ‖u s x‖ ≤ M ∧
      ∀ j : Fin 2, s ^ ((1 + a) / 2) * ‖covD act (B s) j (u s) x‖ ≤ M) :
    firstJetMixed act B T a u ≤ ENNReal.ofReal (3 * M) := by
  rw [firstJetMixed_eq_sup act hT hB hu, show 3 * M = M + (M + M) by ring,
    ENNReal.ofReal_add hM (add_nonneg hM hM), ENNReal.ofReal_add hM hM]
  exact add_le_add
    (iSup_le fun s => iSup_le fun hs => iSup_le fun x => ENNReal.ofReal_le_ofReal (h s hs x).1)
    (add_le_add
      (iSup_le fun s => iSup_le fun hs => iSup_le fun x =>
        ENNReal.ofReal_le_ofReal ((h s hs x).2 0))
      (iSup_le fun s => iSup_le fun hs => iSup_le fun x =>
        ENNReal.ofReal_le_ofReal ((h s hs x).2 1)))

private theorem pointwise_of_firstJetMixed_le (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {T a : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → E} {M : ℝ≥0∞}
    (hT : 0 < T) (hB : SmoothOnPrefix T B) (hu : SmoothOnPrefix T u)
    (hM : M ≠ ⊤) (h : firstJetMixed act B T a u ≤ M) :
    ∀ s ∈ Ioc 0 T, ∀ x, ‖u s x‖ ≤ M.toReal * s ^ (-(a / 2)) ∧
      ∀ j : Fin 2, ‖covD act (B s) j (u s) x‖ ≤ M.toReal * s ^ (-((1 + a) / 2)) := by
  rw [firstJetMixed_eq_sup act hT hB hu] at h
  intro s hs x
  have hpt {f : ℝ → Torus2 → ℝ} (hf : (⨆ (r ∈ Ioc 0 T) (y : Torus2),
      ENNReal.ofReal (f r y)) ≤ M) : f s x ≤ M.toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hM).mp
      ((le_iSup_of_le s (le_iSup_of_le hs (le_iSup (fun y => ENNReal.ofReal (f s y)) x))).trans hf)
  refine ⟨unweight_prefix hs.1 (hpt (le_self_add.trans h)), fun j => ?_⟩
  fin_cases j
  · exact unweight_prefix hs.1 (hpt ((le_self_add.trans le_add_self).trans h))
  · exact unweight_prefix hs.1 (hpt ((le_add_self.trans le_add_self).trans h))

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
private theorem firstJetMixed_le_two_continuity (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {T a : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → E} :
    firstJetMixed act B T a u ≤
      deterministicContinuityNorm act B T a u + deterministicContinuityNorm act B T a u := by
  rw [firstJetMixed, Fin.sum_univ_two]
  let f (j : Fin 3) := weightedDerivativeMixedNorm act B T ⊤ ⊤
    (fun s => s ^ ((((j : ℕ) : ℝ) + a) / 2)) u j
  exact add_le_add (le_iSup f 0) (le_iSup f 1)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
private theorem firstJetMixed_mono (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {t T a : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → E} (ht : t ≤ T) :
    firstJetMixed act B t a u ≤ firstJetMixed act B T a u := by
  refine Finset.sum_le_sum fun j _ => List.sum_le_sum fun w _ => ?_
  exact eLpNorm_mono_measure _ (Measure.restrict_mono (Ioc_subset_Ioc_right ht) le_rfl)

end Norms

section FlatForces

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private noncomputable def firstOrderForce (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (D : Fin 2 → Torus2 → E →L[ℝ] E) (Z : Torus2 → E →L[ℝ] E)
    (B : Torus2 → OneFormVal 𝔤) (u : Torus2 → E) (x : Torus2) : E :=
  (∑ j, D j x (covD act B j u x)) - Z x (u x)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
private theorem covLap_eq_flat_add_firstOrderForce (act : 𝔤 →L[ℝ] E →L[ℝ] E)
    {B : Torus2 → OneFormVal 𝔤} {u : Torus2 → E}
    (hB : ContDiff ℝ 1 (B ∘ torusProj)) (hu : ContDiff ℝ 2 (u ∘ torusProj)) (x : Torus2) :
    covLap ((ContinuousLinearMap.coeLM ℝ).comp act.toLinearMap) B u x =
      (∑ j, torusPartial j (torusPartial j u) x) +
        firstOrderForce ((ContinuousLinearMap.coeLM ℝ).comp act.toLinearMap)
          (covLapFirstOrder act B) (covLapDivergencePotential act B) B u x := by
  rw [covLap_eq_sum_torusPartial_add act hB hu, firstOrderForce,
    covLapDivergencePotential_eq act hB x]
  simp only [covD, LinearMap.comp_apply, ContinuousLinearMap.coeLM_apply,
    ContinuousLinearMap.coe_coe, covLapFirstOrder, covLapZerothOrder, divFlat,
    Fin.sum_univ_two, add_apply, sub_apply, ContinuousLinearMap.comp_apply, map_add, two_smul]
  abel

private theorem covLapCurv_eq_flat_add_firstOrderForce (S : YMHSetting n 𝔤 V)
    {B : Torus2 → OneFormVal 𝔤} {u : Torus2 → OneFormVal 𝔤}
    (hB : ContDiff ℝ 1 (B ∘ torusProj)) (hu : ContDiff ℝ 2 (u ∘ torusProj)) (x : Torus2) :
    covLapCurv S S.bracket B u x =
      (∑ j, torusPartial j (torusPartial j u) x) +
        firstOrderForce (oneFormAct S.bracket)
          (covLapFirstOrder (oneFormAct S.bracket).toContinuousBilinearMap B)
          (fun y => covLapDivergencePotential (oneFormAct S.bracket).toContinuousBilinearMap B y -
            curvatureHeatPotential S S.bracket B y) B u x := by
  rw [covLapCurv_eq_covLap_oneFormAct_add_curvatureHeatPotential S S.bracket hB hu x]
  have he := covLap_eq_flat_add_firstOrderForce (oneFormAct S.bracket).toContinuousBilinearMap
    hB hu x
  change covLap (oneFormAct S.bracket) B u x = _ at he
  rw [he]
  change _ = _ + firstOrderForce
    ((ContinuousLinearMap.coeLM ℝ).comp
      (oneFormAct S.bracket).toContinuousBilinearMap.toLinearMap) _ _ B u x
  simp only [firstOrderForce, sub_apply]
  abel

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
private theorem firstOrderForce_sub (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (D : Fin 2 → Torus2 → E →L[ℝ] E) (Z : Torus2 → E →L[ℝ] E)
    (B : Torus2 → OneFormVal 𝔤) {u v : Torus2 → E}
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) (hv : ContDiff ℝ 1 (v ∘ torusProj)) (x : Torus2) :
    firstOrderForce act D Z B u x - firstOrderForce act D Z B v x =
      firstOrderForce act D Z B (u - v) x := by
  simp only [firstOrderForce, covD_sub_of_contDiff act B hu hv, Pi.sub_apply, map_sub,
    Finset.sum_sub_distrib]
  abel

private theorem continuousOn_covD_prefix (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → E}
    (hB : SmoothOnPrefix T B) (hu : SmoothOnPrefix T u) (j : Fin 2) :
    ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) =>
      covD act (B z.1) j (u z.1) (torusProj z.2)) (Ioc 0 T ×ˢ univ) := by
  have hd := (contDiffOn_torusPartial_Ioc (m := 0) (hu.of_le (by simp)) j).continuousOn
  have hB' := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).continuous.comp_continuousOn
    hB.continuousOn
  exact hd.add ((act.toContinuousBilinearMap.continuous.comp_continuousOn hB').clm_apply
    hu.continuousOn)

private theorem continuousOn_firstOrderForce (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {T : ℝ}
    {D : ℝ → Fin 2 → Torus2 → E →L[ℝ] E} {Z : ℝ → Torus2 → E →L[ℝ] E}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → E}
    (hB : SmoothOnPrefix T B) (hu : SmoothOnPrefix T u)
    (hD : ∀ j, ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => D z.1 j (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hZ : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => Z z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ)) :
    ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) =>
      firstOrderForce act (D z.1) (Z z.1) (B z.1) (u z.1) (torusProj z.2))
      (Ioc 0 T ×ˢ univ) :=
  (continuousOn_finsetSum _ fun j _ => (hD j).clm_apply
    (continuousOn_covD_prefix act hB hu j)).sub (hZ.clm_apply hu.continuousOn)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
private theorem continuousOn_correctedPotential {T : ℝ}
    {D : ℝ → Fin 2 → Torus2 → E →L[ℝ] E} {Z : ℝ → Torus2 → E →L[ℝ] E}
    (hD : ∀ j, SmoothOnPrefix T (fun s => D s j))
    (hZ : ∀ a, 0 < a → a < T →
      ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => Z z.1 (torusProj z.2)) (Icc a T ×ˢ univ)) :
    ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) =>
      (Z z.1 (torusProj z.2) - ∑ j, torusPartial j (D z.1 j) (torusProj z.2)))
      (Ioc 0 T ×ˢ univ) :=
  (continuousOn_positive_slabs hZ).sub (continuousOn_finsetSum _ fun j _ =>
    (contDiffOn_torusPartial_Ioc (f := fun s => D s j) (m := 0)
      ((hD j).of_le (by simp : (0 : ℕ∞ω) + 1 ≤ (⊤ : ℕ∞))) j).continuousOn)

end FlatForces

private theorem continuousOn_systemNonlinearForces (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B C : ℝ → Torus2 → OneFormVal 𝔤} {H : ℝ → Torus2 → V}
    (hB : SmoothOnPrefix T B) (hC : SmoothOnPrefix T C) (hH : SmoothOnPrefix T H) :
    ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) =>
      deterministicConnectionForce S (B z.1) (C z.1) (H z.1) (torusProj z.2))
      (Ioc 0 T ×ˢ univ) ∧
    ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) =>
      deterministicHiggsForce S (B z.1) (C z.1) (H z.1) (torusProj z.2))
      (Ioc 0 T ×ˢ univ) := by
  let L := S.bracket.toContinuousBilinearMap
  let R := S.ρStar.toContinuousLinearMap
  let J := ((TensorProduct.mk ℝ V V).compr₂ (bil S)).toContinuousBilinearMap
  have hCi (i : Fin 2) : SmoothOnPrefix T (fun s x => C s x i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp_contDiffOn hC
  have hBracket {f g : ℝ × (Fin 2 → ℝ) → 𝔤}
      (hf : ContinuousOn f (Ioc 0 T ×ˢ univ)) (hg : ContinuousOn g (Ioc 0 T ×ˢ univ)) :
      ContinuousOn (fun z => S.bracket (f z) (g z)) (Ioc 0 T ×ˢ univ) :=
    (L.continuous.comp_continuousOn hf).clm_apply hg
  have hSelf : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) =>
      backgroundDeturckForce S (B z.1) (C z.1) (torusProj z.2)) (Ioc 0 T ×ˢ univ) := by
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.continuous.comp_continuousOn
    apply continuousOn_pi.mpr
    intro i
    exact continuousOn_finsetSum _ fun j _ =>
      (((hBracket (hCi j).continuousOn
        (continuousOn_covD_prefix S.bracket hB (hCi i) j)).const_smul (2 : ℝ)).sub
        (hBracket (hCi j).continuousOn (continuousOn_covD_prefix S.bracket hB (hCi j) i))).add
        (hBracket (hCi j).continuousOn (hBracket (hCi j).continuousOn (hCi i).continuousOn))
  have hCur : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) =>
      deterministicHiggsCurrent S (B z.1 + C z.1) (H z.1) (torusProj z.2))
      (Ioc 0 T ×ˢ univ) := by
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.continuous.comp_continuousOn
    apply continuousOn_pi.mpr
    intro i
    exact (J.continuous.comp_continuousOn hH.continuousOn).clm_apply
      (continuousOn_covD_prefix (higgsAct S) (B := B + C) (hB.add hC) hH i)
  refine ⟨hSelf.add hCur, ?_⟩
  have hR (i : Fin 2) := R.continuous.comp_continuousOn (hCi i).continuousOn
  exact ((continuousOn_finsetSum _ fun j _ =>
    ((hR j).clm_apply (continuousOn_covD_prefix (higgsAct S) hB hH j)).const_smul (2 : ℝ)).add
    (continuousOn_finsetSum _ fun j _ => (hR j).clm_apply ((hR j).clm_apply hH.continuousOn))).sub
      ((hH.continuousOn.norm.pow 2).smul hH.continuousOn)

private theorem background_divCurvature_prefix (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsDeterministicBackground S κ T B₀ B) :
    ∃ M : ℝ, ∀ s ∈ Ioc 0 T, ∀ x : Torus2,
      s ^ ((2 + κ) / 2) * ‖covDivCurvature S (B s) x‖ ≤ M := by
  let Q (j : Fin 2) := ⨆ s ∈ Ioc 0 T, ⨆ x : Torus2,
    ENNReal.ofReal (s ^ (1 + κ / 2)) *
      ‖covD S.bracket (B s) j (fun y => curvature S (B s) y 0 1) x‖ₑ
  have hQ (j : Fin 2) : Q j ≠ ⊤ :=
    ((Finset.single_le_sum (f := Q) (fun _ _ => zero_le) (Finset.mem_univ j)).trans_lt
      hB.2.2).ne
  refine ⟨(Q 1).toReal + (Q 0).toReal, fun s hs x => ?_⟩
  have hD (j : Fin 2) : s ^ (1 + κ / 2) *
      ‖covD S.bracket (B s) j (fun y => curvature S (B s) y 0 1) x‖ ≤ (Q j).toReal := by
    refine (ENNReal.ofReal_le_iff_le_toReal (hQ j)).mp ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _), ofReal_norm]
    exact le_iSup_of_le s (le_iSup_of_le hs (le_iSup (fun y =>
      ENNReal.ofReal (s ^ (1 + κ / 2)) *
        ‖covD S.bracket (B s) j (fun z => curvature S (B s) z 0 1) y‖ₑ) x))
  rw [show (2 + κ) / 2 = 1 + κ / 2 by ring]
  refine (mul_le_mul_of_nonneg_left (norm_oneFormVal_le _) (Real.rpow_nonneg hs.1.le _)).trans ?_
  rw [mul_add, covDivCurvature_apply_zero, covDivCurvature_apply_one, norm_neg]
  exact add_le_add (hD 1) (hD 0)

private theorem background_curvature_prefix (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsDeterministicBackground S κ T B₀ B) :
    ∃ M : ℝ, ∀ s ∈ Ioc 0 T, ∀ x : Torus2,
      s ^ ((1 + κ) / 2) * ‖curvature S (B s) x 0 1‖ ≤ M := by
  let Q := ⨆ s ∈ Ioc 0 T, ⨆ x : Torus2,
    ENNReal.ofReal (s ^ ((1 + κ) / 2)) * ‖curvature S (B s) x 0 1‖ₑ
  refine ⟨Q.toReal, fun s hs x => ?_⟩
  apply (ENNReal.ofReal_le_iff_le_toReal hB.2.1.ne).mp
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _), ofReal_norm]
  exact le_iSup_of_le s (le_iSup_of_le hs (le_iSup (fun y =>
    ENNReal.ofReal (s ^ ((1 + κ) / 2)) * ‖curvature S (B s) y 0 1‖ₑ) x))

private theorem mul_prefix_bounds {s u v A B a b β : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) (hβ : a + b ≤ β) (hv : 0 ≤ v) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : u ≤ A * s ^ (-a)) (hv' : v ≤ B * s ^ (-b)) :
    u * v ≤ A * B * s ^ (-β) := by
  calc
    _ ≤ (A * s ^ (-a)) * (B * s ^ (-b)) :=
      mul_le_mul hu hv' hv (mul_nonneg hA (Real.rpow_nonneg hs.le _))
    _ = A * B * s ^ (-(a + b)) := by rw [neg_add, Real.rpow_add hs]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hs hs₁ (neg_le_neg hβ)) (mul_nonneg hA hB)

omit [FiniteDimensional ℝ 𝔤] in
private theorem firstOrderForce_le_prefix
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {D : Fin 2 → Torus2 → E →L[ℝ] E} {Z : Torus2 → E →L[ℝ] E}
    {B : Torus2 → OneFormVal 𝔤} {u : Torus2 → E} {x : Torus2}
    {s a b c e β K M : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (h₁ : a + c ≤ β) (h₂ : b + e ≤ β)
    (hD : ∀ j, ‖D j x‖ ≤ K * s ^ (-a)) (hZ : ‖Z x‖ ≤ K * s ^ (-b))
    (hu : ‖u x‖ ≤ M * s ^ (-e)) (hDu : ∀ j, ‖covD act B j u x‖ ≤ M * s ^ (-c)) :
    ‖firstOrderForce act D Z B u x‖ ≤ (3 * K * M) * s ^ (-β) := by
  have hTerm (j : Fin 2) : ‖D j x (covD act B j u x)‖ ≤ K * M * s ^ (-β) :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_prefix_bounds hs hs₁ h₁ (norm_nonneg _) hK hM (hD j) (hDu j))
  have hZero : ‖Z x (u x)‖ ≤ K * M * s ^ (-β) :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_prefix_bounds hs hs₁ h₂ (norm_nonneg _) hK hM hZ hu)
  unfold firstOrderForce
  rw [Fin.sum_univ_two]
  exact ((norm_sub_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add (hTerm 0) (hTerm 1))) hZero)).trans_eq
      (by ring)

private theorem nonlinear_prefix_products {κ s M d b₀ b₁ h₀ h₁ db₀ db₁ dh₀ dh₁ : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hs : 0 < s) (hs₁ : s ≤ 1)
    (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hb₀ : b₀ ≤ M) (hb₁ : b₁ ≤ M * s ^ (-(1 / 2 : ℝ)))
    (hh₀ : h₀ ≤ M * s ^ (-(κ / 2))) (hh₁ : h₁ ≤ M * s ^ (-((1 + κ) / 2)))
    (hdb₀ : db₀ ≤ d) (hdb₁ : db₁ ≤ d * s ^ (-(1 / 2 : ℝ)))
    (hdh₀ : dh₀ ≤ d * s ^ (-(κ / 2))) (hdh₁ : dh₁ ≤ d * s ^ (-((1 + κ) / 2)))
    (hb₀' : 0 ≤ b₀) (hb₁' : 0 ≤ b₁) (hh₀' : 0 ≤ h₀) (hh₁' : 0 ≤ h₁)
    (hdb₁' : 0 ≤ db₁) (hdh₁' : 0 ≤ dh₁) :
    db₀ * (b₁ + b₀ ^ 2 + h₀ ^ 2) + b₀ * db₁ +
        dh₀ * (h₁ + b₀ * h₀) + h₀ * dh₁ ≤
      ((4 * M + 3 * M ^ 2) * d) * s ^ (-(1 / 2 + κ)) ∧
    db₀ * (h₁ + b₀ * h₀) + b₀ * dh₁ + dh₀ * (b₀ ^ 2 + h₀ ^ 2) ≤
      ((2 * M + 3 * M ^ 2) * d) * s ^ (-(1 / 2 + κ)) := by
  have hB : b₀ ≤ M * s ^ (-(0 : ℝ)) := by simpa using hb₀
  have hDb : db₀ ≤ d * s ^ (-(0 : ℝ)) := by simpa using hdb₀
  have hBB : b₀ ^ 2 ≤ (M * M) * s ^ (-(0 : ℝ)) := by
    rw [pow_two]
    exact mul_prefix_bounds hs hs₁ (by norm_num) hb₀' hM hM hB hB
  have hHH : h₀ ^ 2 ≤ (M * M) * s ^ (-κ) := by
    rw [pow_two]
    exact mul_prefix_bounds hs hs₁ (by ring_nf; rfl) hh₀' hM hM hh₀ hh₀
  have hBH : b₀ * h₀ ≤ (M * M) * s ^ (-(κ / 2)) :=
    mul_prefix_bounds hs hs₁ (by simp) hh₀' hM hM hB hh₀
  have hMul {u v A B a b : ℝ} (hv : 0 ≤ v) (hA : 0 ≤ A) (hB : 0 ≤ B)
      (hu : u ≤ A * s ^ (-a)) (hv' : v ≤ B * s ^ (-b)) (hab : a + b ≤ 1 / 2 + κ) :
      u * v ≤ A * B * s ^ (-(1 / 2 + κ)) :=
    mul_prefix_bounds hs hs₁ hab hv hA hB hu hv'
  have h₁c := hMul hb₁' hd hM hDb hb₁ (by linarith)
  have h₂c := hMul (sq_nonneg b₀) hd (mul_nonneg hM hM) hDb hBB (by linarith)
  have h₃c := hMul (sq_nonneg h₀) hd (mul_nonneg hM hM) hDb hHH (by linarith)
  have h₄c := hMul hdb₁' hM hd hB hdb₁ (by linarith)
  have h₅c := hMul hh₁' hd hM hdh₀ hh₁ (by linarith)
  have h₆c := hMul (mul_nonneg hb₀' hh₀') hd (mul_nonneg hM hM) hdh₀ hBH (by linarith)
  have h₇c := hMul hdh₁' hM hd hh₀ hdh₁ (by linarith)
  have h₁h := hMul hh₁' hd hM hDb hh₁ (by linarith)
  have h₂h := hMul (mul_nonneg hb₀' hh₀') hd (mul_nonneg hM hM) hDb hBH (by linarith)
  have h₃h := hMul hdh₁' hM hd hB hdh₁ (by linarith)
  have h₄h := hMul (sq_nonneg b₀) hd (mul_nonneg hM hM) hdh₀ hBB (by linarith)
  have h₅h := hMul (sq_nonneg h₀) hd (mul_nonneg hM hM) hdh₀ hHH (by linarith)
  exact ⟨by linarith only [h₁c, h₂c, h₃c, h₄c, h₅c, h₆c, h₇c],
    by linarith only [h₁h, h₂h, h₃h, h₄h, h₅h]⟩

omit [FiniteDimensional ℝ 𝔤] in
private theorem forceJetSize_first_orders
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : Torus2 → OneFormVal 𝔤)
    (u : Torus2 → E) (x : Torus2) :
    deterministicForceJetSize act B u x 0 = ‖u x‖ ∧
      deterministicForceJetSize act B u x 1 = ∑ j : Fin 2, ‖covD act B j u x‖ := by
  simp [deterministicForceJetSize, covariantDerivativeWords, covariantDerivativeWord,
    Fin.sum_univ_two]

omit [FiniteDimensional ℝ 𝔤] in
private theorem forceJetSize_nonnegative
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤) (u : Torus2 → E)
    (x : Torus2) (j : ℕ) :
    0 ≤ deterministicForceJetSize act A u x j :=
  List.sum_nonneg fun z hz => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz
    exact norm_nonneg _

private theorem nonlinear_force_diff_prefix (S : YMHSetting n 𝔤 V) {κ : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) : ∃ K : ℝ, 0 < K ∧
    ∀ {A C C' : Torus2 → OneFormVal 𝔤} {H H' : Torus2 → V} {s M d : ℝ},
      ContDiff ℝ 1 (A ∘ torusProj) → ContDiff ℝ 2 (C ∘ torusProj) →
      ContDiff ℝ 2 (C' ∘ torusProj) → ContDiff ℝ 2 (H ∘ torusProj) →
      ContDiff ℝ 2 (H' ∘ torusProj) → 0 < s → s ≤ 1 → 0 ≤ M → 0 ≤ d →
      ∀ x : Torus2,
      let conn := fun u => deterministicForceJetSize (oneFormAct S.bracket) A u x
      let higgs := fun u => deterministicForceJetSize (higgsAct S) A u x
      conn C 0 + conn C' 0 ≤ M →
      conn C 1 + conn C' 1 ≤ M * s ^ (-(1 / 2 : ℝ)) →
      higgs H 0 + higgs H' 0 ≤ M * s ^ (-(κ / 2)) →
      higgs H 1 + higgs H' 1 ≤ M * s ^ (-((1 + κ) / 2)) →
      conn (C - C') 0 ≤ d → conn (C - C') 1 ≤ d * s ^ (-(1 / 2 : ℝ)) →
      higgs (H - H') 0 ≤ d * s ^ (-(κ / 2)) →
      higgs (H - H') 1 ≤ d * s ^ (-((1 + κ) / 2)) →
      ‖deterministicConnectionForce S A C H x - deterministicConnectionForce S A C' H' x‖ ≤
          (K * (4 * M + 3 * M ^ 2) * d) * s ^ (-(1 / 2 + κ)) ∧
      ‖deterministicHiggsForce S A C H x - deterministicHiggsForce S A C' H' x‖ ≤
          (K * (4 * M + 3 * M ^ 2) * d) * s ^ (-(1 / 2 + κ)) := by
  obtain ⟨K, hK, hEst⟩ := exists_deterministicForces_sub_jetSize_le S
  refine ⟨K, hK, ?_⟩
  intro A C C' H H' s M d hA hC hC' hH hH' hs hs₁ hM hd x
  dsimp only
  intro hb₀ hb₁ hh₀ hh₁ hdb₀ hdb₁ hdh₀ hdh₁
  let conn (u : Torus2 → OneFormVal 𝔤) :=
    deterministicForceJetSize (oneFormAct S.bracket) A u x
  let higgs (u : Torus2 → V) := deterministicForceJetSize (higgsAct S) A u x
  have hc (u : Torus2 → OneFormVal 𝔤) (j : ℕ) : 0 ≤ conn u j :=
    forceJetSize_nonnegative (oneFormAct S.bracket) A u x j
  have hh (u : Torus2 → V) (j : ℕ) : 0 ≤ higgs u j :=
    forceJetSize_nonnegative (higgsAct S) A u x j
  obtain ⟨hP, hQ⟩ := nonlinear_prefix_products hκ hκ' hs hs₁ hM hd
    hb₀ hb₁ hh₀ hh₁ hdb₀ hdb₁ hdh₀ hdh₁
    (add_nonneg (hc C 0) (hc C' 0)) (add_nonneg (hc C 1) (hc C' 1))
    (add_nonneg (hh H 0) (hh H' 0)) (add_nonneg (hh H 1) (hh H' 1))
    (hc (C - C') 1) (hh (H - H') 1)
  have hEst' := hEst hA hC hC' hH hH' x
  dsimp only at hEst'
  have hConn := hEst'.1
  have hHiggs := hEst'.2.2.1
  rw [(forceJetSize_first_orders (oneFormAct S.bracket) A _ x).1] at hConn
  rw [(forceJetSize_first_orders (higgsAct S) A _ x).1] at hHiggs
  refine ⟨hConn.trans ((mul_le_mul_of_nonneg_left hP hK.le).trans_eq (by ring)),
    hHiggs.trans ((mul_le_mul_of_nonneg_left hQ hK.le).trans ?_)⟩
  rw [← mul_assoc, ← mul_assoc]
  gcongr
  linarith only [hM]

private theorem firstJetMixed_le_of_flat_prefix
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {κ T a A L : ℝ}
    (hκ' : κ < 1 / 2) (ha : 0 ≤ a) (hT : 0 < T) (hT₁ : T ≤ 1)
    (hA : 0 ≤ A) (hL : 0 ≤ L)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → E}
    (hB : SmoothOnPrefix T B) (hu : SmoothOnPrefix T u)
    (hCoeff : ∀ s ∈ Ioc 0 T, ∀ x (j : Fin 2) (v : E),
      ‖act (B s x j) v‖ ≤ (L * s ^ (-(κ / 2))) * ‖v‖)
    (hFlat : ∀ s ∈ Ioc 0 T, ∀ x,
      ‖u s x‖ + Real.sqrt s * (∑ j : Fin 2, ‖torusPartial j (u s) x‖) ≤
        A * s ^ (1 / 2 - κ)) :
    firstJetMixed act B T a u ≤ ENNReal.ofReal (3 * ((1 + L) * (A * T ^ (1 / 2 - κ)))) := by
  let W := A * T ^ (1 / 2 - κ)
  have hW : 0 ≤ W := mul_nonneg hA (Real.rpow_nonneg hT.le _)
  apply firstJetMixed_le_of_pointwise act hT hB hu (show 0 ≤ (1 + L) * W by positivity)
  intro s hs x
  have hs₁ := hs.2.trans hT₁
  have hJ := (hFlat s hs x).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hs.1.le hs.2 (by linarith)) hA)
  have hV : ‖u s x‖ ≤ W := (le_add_of_nonneg_right
    (mul_nonneg (Real.sqrt_nonneg s) (Finset.sum_nonneg fun _ _ => norm_nonneg _))).trans hJ
  have hwt : s ^ (a / 2) ≤ 1 := Real.rpow_le_one hs.1.le hs₁ (by positivity)
  refine ⟨(mul_le_mul_of_nonneg_right hwt (norm_nonneg _)).trans
    (by rw [one_mul]; exact hV.trans (le_mul_of_one_le_left hW (by linarith))), fun j => ?_⟩
  have hP : s ^ (1 / 2 : ℝ) * ‖torusPartial j (u s) x‖ ≤ W := by
    rw [← Real.sqrt_eq_rpow]
    refine (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun i _ => norm_nonneg (torusPartial i (u s) x))
        (Finset.mem_univ j)) (Real.sqrt_nonneg s)).trans ?_
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans hJ
  have hAct : s ^ (1 / 2 : ℝ) * ‖act (B s x j) (u s x)‖ ≤ L * W := by
    calc
      _ ≤ s ^ (1 / 2 : ℝ) * ((L * s ^ (-(κ / 2))) * ‖u s x‖) :=
        mul_le_mul_of_nonneg_left (hCoeff s hs x j (u s x)) (Real.rpow_nonneg hs.1.le _)
      _ = s ^ (1 / 2 - κ / 2) * (L * ‖u s x‖) := by
        rw [sub_eq_add_neg, Real.rpow_add hs.1]
        ring
      _ ≤ L * W := (mul_le_mul_of_nonneg_right
        (Real.rpow_le_one hs.1.le hs₁ (by linarith)) (mul_nonneg hL (norm_nonneg _))).trans
          (by rw [one_mul]; exact mul_le_mul_of_nonneg_left hV hL)
  have hCov : s ^ (1 / 2 : ℝ) * ‖covD act (B s) j (u s) x‖ ≤ (1 + L) * W := by
    unfold covD
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_nonneg hs.1.le _)).trans ?_
    rw [mul_add, add_mul, one_mul]
    exact add_le_add hP hAct
  rw [show (1 + a) / 2 = a / 2 + 1 / 2 by ring, Real.rpow_add hs.1, mul_assoc]
  exact (mul_le_mul_of_nonneg_right hwt
    (mul_nonneg (Real.rpow_nonneg hs.1.le _) (norm_nonneg _))).trans (by rwa [one_mul])

private theorem weight_prefix {s a z M : ℝ} (hs : 0 < s) (h : z ≤ M * s ^ (-a)) :
    s ^ a * z ≤ M := by
  calc
    _ ≤ s ^ a * (M * s ^ (-a)) := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hs.le _)
    _ = M := by rw [mul_left_comm, ← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero, mul_one]

private theorem firstJet_pair_bounds
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {T a : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u v : ℝ → Torus2 → E}
    (hT : 0 < T) (hB : SmoothOnPrefix T B) (hu : SmoothOnPrefix T u) (hv : SmoothOnPrefix T v)
    (hU : deterministicContinuityNorm act B T a u < ⊤)
    (hV : deterministicContinuityNorm act B T a v < ⊤) :
    ∃ M : ℝ, 0 ≤ M ∧ firstJetMixed act B T a (u - v) < ⊤ ∧
      ∀ s ∈ Ioc 0 T, ∀ x,
        deterministicForceJetSize act (B s) (u s) x 0 +
          deterministicForceJetSize act (B s) (v s) x 0 ≤ M * s ^ (-(a / 2)) ∧
        deterministicForceJetSize act (B s) (u s) x 1 +
          deterministicForceJetSize act (B s) (v s) x 1 ≤ M * s ^ (-((1 + a) / 2)) := by
  let U := firstJetMixed act B T a u
  let V := firstJetMixed act B T a v
  have hUf : U ≠ ⊤ :=
    (firstJetMixed_le_two_continuity act |>.trans_lt (ENNReal.add_lt_top.mpr ⟨hU, hU⟩)).ne
  have hVf : V ≠ ⊤ :=
    (firstJetMixed_le_two_continuity act |>.trans_lt (ENNReal.add_lt_top.mpr ⟨hV, hV⟩)).ne
  let M := U.toReal + V.toReal
  have hM : 0 ≤ M := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have h1 := pointwise_of_firstJetMixed_le act hT hB hu hUf le_rfl
  have h2 := pointwise_of_firstJetMixed_le act hT hB hv hVf le_rfl
  have hVal (s : ℝ) (hs : s ∈ Ioc 0 T) (x : Torus2) :
      ‖u s x‖ + ‖v s x‖ ≤ M * s ^ (-(a / 2)) := by
    rw [add_mul]
    exact add_le_add (h1 s hs x).1 (h2 s hs x).1
  have hGrad (s : ℝ) (hs : s ∈ Ioc 0 T) (x : Torus2) (j : Fin 2) :
      ‖covD act (B s) j (u s) x‖ + ‖covD act (B s) j (v s) x‖ ≤
        M * s ^ (-((1 + a) / 2)) := by
    rw [add_mul]
    exact add_le_add ((h1 s hs x).2 j) ((h2 s hs x).2 j)
  refine ⟨2 * M, by positivity, ?_, fun s hs x => ?_⟩
  · refine (firstJetMixed_le_of_pointwise act hT hB (hu.sub hv) hM
      (fun s hs x => ⟨weight_prefix hs.1 ((norm_sub_le _ _).trans (hVal s hs x)), ?_⟩)).trans_lt
        ENNReal.ofReal_lt_top
    intro j
    have hUs := (contDiff_torusLift_slice hu hs).of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))
    have hVs := (contDiff_torusLift_slice hv hs).of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))
    apply weight_prefix hs.1
    change ‖covD act (B s) j (u s - v s) x‖ ≤ _
    rw [covD_sub_of_contDiff act (B s) hUs hVs]
    exact (norm_sub_le _ _).trans (hGrad s hs x j)
  · rw [(forceJetSize_first_orders act _ _ _).1, (forceJetSize_first_orders act _ _ _).1,
      (forceJetSize_first_orders act _ _ _).2, (forceJetSize_first_orders act _ _ _).2,
      Fin.sum_univ_two, Fin.sum_univ_two]
    refine ⟨(hVal s hs x).trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg hs.1.le _)), ?_⟩
    linarith only [hGrad s hs x 0, hGrad s hs x 1]

omit [FiniteDimensional ℝ 𝔤] in
private theorem firstOrderForce_continuous_coefficients
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (act : 𝔤 →L[ℝ] E →L[ℝ] E) {T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : SmoothOnPrefix T B) :
    (∀ j, ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) =>
      covLapFirstOrder act (B z.1) j (torusProj z.2)) (Ioc 0 T ×ˢ univ)) ∧
    ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) =>
      covLapDivergencePotential act (B z.1) (torusProj z.2)) (Ioc 0 T ×ˢ univ) := by
  have hD (j : Fin 2) : SmoothOnPrefix T (fun s => covLapFirstOrder act (B s) j) :=
    contDiffOn_covLapFirstOrder_lift act hB j
  refine ⟨fun j => (hD j).continuousOn, ?_⟩
  exact continuousOn_correctedPotential (D := fun s => covLapFirstOrder act (B s))
    (Z := fun s => covLapZerothOrder act (B s)) hD (fun a ha haT => by
      have hsub : Icc a T ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
        prod_mono (fun _ hs => ⟨ha.trans_le hs.1, hs.2⟩) Subset.rfl
      exact (contDiffOn_covLapZerothOrder_lift act haT (m := 0)
        ((hB.of_le (by simp : (0 : ℕ∞ω) + 1 ≤ (⊤ : ℕ∞))).mono hsub)).continuousOn)

private theorem continuousOn_curvatureHeatPotential_prefix (S : YMHSetting n 𝔤 V) {T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : SmoothOnPrefix T B) :
    ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) =>
      curvatureHeatPotential S S.bracket (B z.1) (torusProj z.2)) (Ioc 0 T ×ˢ univ) := by
  apply continuousOn_positive_slabs
  intro a ha haT
  have hsub : Icc a T ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
    prod_mono (fun _ hs => ⟨ha.trans_le hs.1, hs.2⟩) Subset.rfl
  have hF : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) =>
      curvature S (B z.1) (torusProj z.2)) (Icc a T ×ˢ univ) := by
    refine continuousOn_pi.mpr (fun i => continuousOn_pi.mpr (fun j => ?_))
    exact (contDiffOn_curvature_torusLift S haT (m := 0)
      ((hB.of_le (by simp : (0 : ℕ∞ω) + 1 ≤ (⊤ : ℕ∞))).mono hsub) i j).continuousOn
  exact ((curvatureHeatAction S.bracket).continuous.comp_continuousOn hF).const_smul (2 : ℝ)

omit [FiniteDimensional ℝ 𝔤] in
private theorem classical_firstOrder_diff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u v N N' : ℝ → Torus2 → E}
    {D : ℝ → Fin 2 → Torus2 → E →L[ℝ] E} {Z : ℝ → Torus2 → E →L[ℝ] E}
    {L : ℝ → (Torus2 → E) → Torus2 → E}
    (hu : IsClassicalSolOn (fun s f x => L s f x + N s x) (Ioc 0 T) u)
    (hv : IsClassicalSolOn (fun s f x => L s f x + N' s x) (Ioc 0 T) v)
    (hL : ∀ s ∈ Ioc 0 T, ∀ (f : Torus2 → E) (x : Torus2),
      ContDiff ℝ 2 (f ∘ torusProj) → L s f x =
        (∑ j, torusPartial j (torusPartial j f) x) +
          firstOrderForce act (D s) (Z s) (B s) f x) :
    IsClassicalSolOn (fun s f x =>
      (∑ j, torusPartial j (torusPartial j f) x) +
        (firstOrderForce act (D s) (Z s) (B s) ((u - v) s) x + (N - N') s x))
      (Ioc 0 T) (u - v) := by
  let U (s : ℝ) (x : Torus2) := firstOrderForce act (D s) (Z s) (B s) (u s) x + N s x
  let V (s : ℝ) (x : Torus2) := firstOrderForce act (D s) (Z s) (B s) (v s) x + N' s x
  have lift {w Q : ℝ → Torus2 → E}
      (hw : IsClassicalSolOn (fun s f x => L s f x + Q s x) (Ioc 0 T) w) :
      IsClassicalSolOn (fun s f x => (∑ j, torusPartial j (torusPartial j f) x) +
        (firstOrderForce act (D s) (Z s) (B s) (w s) x + Q s x)) (Ioc 0 T) w := by
    refine ⟨hw.1, fun s hs x => ?_⟩
    have h := hw.2 s hs x
    have hs' := interior_subset hs
    change HasDerivAt (fun r => w r x) (L s (w s) x + Q s x) s at h
    rw [hL s hs' (w s) x ((contDiff_torusLift_slice hw.1 hs').of_le (by simp)), add_assoc] at h
    exact h
  have h := flat_classical_sub (F := U) (G := V) (lift hu) (lift hv)
  refine ⟨h.1, fun s hs x => ?_⟩
  have he :=
    firstOrderForce_sub act (D s) (Z s) (B s)
      ((contDiff_torusLift_slice hu.1 (interior_subset hs)).of_le (by simp))
      ((contDiff_torusLift_slice hv.1 (interior_subset hs)).of_le (by simp)) x
  have hFG : (U - V) s x =
      firstOrderForce act (D s) (Z s) (B s) ((u - v) s) x + (N - N') s x := by
    change _ - _ = _ + (N s x - N' s x)
    dsimp only [U, V]
    rw [add_sub_add_comm, he]
    rfl
  beta_reduce
  rw [← hFG]
  exact h.2 s hs x

private theorem exists_connection_prefix_coefficients (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1)
    {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsDeterministicBackground S κ T B₀ B) :
    let L := (oneFormAct S.bracket).toContinuousBilinearMap
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Ioc 0 T, ∀ x : Torus2,
      (∀ j, ‖covLapFirstOrder L (B s) j x‖ ≤ K * s ^ (-(κ / 2))) ∧
      ‖covLapDivergencePotential L (B s) x - curvatureHeatPotential S S.bracket (B s) x‖ ≤
        K * s ^ (-((1 + κ) / 2)) := by
  let L := (oneFormAct S.bracket).toContinuousBilinearMap
  obtain ⟨K, hK, hCoeff⟩ := exists_weighted_covLapDivergenceCoefficients L hκ hT hB.1.2.1
    (background_divCurvature_prefix S hB)
  obtain ⟨F, hF⟩ := background_curvature_prefix S hB
  have hF₀ : 0 ≤ F := (mul_nonneg (Real.rpow_nonneg hT.le _) (norm_nonneg _)).trans
    (hF T ⟨hT, le_rfl⟩ 0)
  let Q := 2 * ‖S.bracket.toContinuousBilinearMap‖
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨K + Q * F, by positivity, fun s hs x => ?_⟩
  constructor
  · intro j
    exact (unweight_prefix hs.1 ((hCoeff s hs x).1 j)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hQ hF₀))
        (Real.rpow_nonneg hs.1.le _))
  · have hZ : ‖covLapDivergencePotential L (B s) x‖ ≤ K * s ^ (-((1 + κ) / 2)) :=
      (unweight_prefix hs.1 (hCoeff s hs x).2).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hs.1 (hs.2.trans hT₁) (by linarith)) hK)
    have hCurv := (norm_curvatureHeatPotential_bracket_le S (B s) x).trans
      (mul_le_mul_of_nonneg_left (unweight_prefix hs.1 (hF s hs x)) hQ)
    rw [add_mul, mul_assoc Q F]
    exact (norm_sub_le _ _).trans (add_le_add hZ hCurv)

omit [FiniteDimensional ℝ 𝔤] in
private theorem double_firstJet_bounds
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {s a d : ℝ} (hs : 0 < s) (hd : 0 ≤ d) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {B : Torus2 → OneFormVal 𝔤} {u : Torus2 → E} {x : Torus2}
    (h : ‖u x‖ ≤ d * s ^ (-(a / 2)) ∧
      ∀ j, ‖covD act B j u x‖ ≤ d * s ^ (-((1 + a) / 2))) :
    ‖u x‖ ≤ (2 * d) * s ^ (-(a / 2)) ∧
      (∀ j, ‖covD act B j u x‖ ≤ (2 * d) * s ^ (-((1 + a) / 2))) ∧
      deterministicForceJetSize act B u x 0 ≤ (2 * d) * s ^ (-(a / 2)) ∧
      deterministicForceJetSize act B u x 1 ≤ (2 * d) * s ^ (-((1 + a) / 2)) := by
  have hle : d ≤ 2 * d := le_mul_of_one_le_left hd (by norm_num)
  have h₀ := h.1.trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hs.le _))
  refine ⟨h₀, fun j => (h.2 j).trans
    (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hs.le _)), ?_, ?_⟩
  · rwa [(forceJetSize_first_orders act _ _ _).1]
  · rw [(forceJetSize_first_orders act _ _ _).2, Fin.sum_univ_two, two_mul, add_mul]
    exact add_le_add (h.2 0) (h.2 1)

private theorem norm_oneFormAct_bracket_prefix (S : YMHSetting n 𝔤 V)
    (b : 𝔤) (w : OneFormVal 𝔤) :
    ‖oneFormAct S.bracket b w‖ ≤ 2 * ‖S.bracket.toContinuousBilinearMap‖ * ‖b‖ * ‖w‖ := by
  let A := S.bracket.toContinuousBilinearMap
  have h (j : Fin 2) : ‖oneFormAct S.bracket b w j‖ ≤ ‖A‖ * ‖b‖ * ‖w‖ :=
    (A.le_opNorm₂ b (w j)).trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le w j)
      (mul_nonneg (ContinuousLinearMap.opNorm_nonneg A) (norm_nonneg b)))
  exact ((norm_oneFormVal_le _).trans (add_le_add (h 0) (h 1))).trans_eq (by dsimp [A]; ring)

private theorem norm_add_forces_le_prefix {E : Type*} [NormedAddCommGroup E] {u v : E}
    {s β k K N d : ℝ} (hs : 0 < s) (hd : 0 ≤ d) (hk : k ≤ K)
    (hu : ‖u‖ ≤ (3 * k * d) * s ^ (-β)) (hv : ‖v‖ ≤ (N * d) * s ^ (-β)) :
    ‖u + v‖ ≤ ((1 + 3 * K + N) * d) * s ^ (-β) := by
  refine (norm_add_le _ _).trans ((add_le_add hu hv).trans ?_)
  rw [← add_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hd)
    (Real.rpow_nonneg hs.le _)

private noncomputable def connectionDifferenceForce (S : YMHSetting n 𝔤 V)
    (B C C' : ℝ → Torus2 → OneFormVal 𝔤) (H H' : ℝ → Torus2 → V) (s : ℝ) (x : Torus2) :
    OneFormVal 𝔤 :=
  let act := oneFormAct S.bracket
  let L := act.toContinuousBilinearMap
  firstOrderForce act (covLapFirstOrder L (B s))
    (fun y => covLapDivergencePotential L (B s) y - curvatureHeatPotential S S.bracket (B s) y)
    (B s) ((C - C') s) x +
      (deterministicConnectionForce S (B s) (C s) (H s) x -
        deterministicConnectionForce S (B s) (C' s) (H' s) x)

private noncomputable def higgsDifferenceForce (S : YMHSetting n 𝔤 V)
    (B C C' : ℝ → Torus2 → OneFormVal 𝔤) (H H' : ℝ → Torus2 → V) (s : ℝ) (x : Torus2) : V :=
  let L := S.ρStar.toContinuousLinearMap
  firstOrderForce (higgsAct S) (covLapFirstOrder L (B s)) (covLapDivergencePotential L (B s))
    (B s) ((H - H') s) x +
      (deterministicHiggsForce S (B s) (C s) (H s) x -
        deterministicHiggsForce S (B s) (C' s) (H' s) x)

private theorem exists_systemDifferenceForce_prefix_bounds (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} {B₀ : TestDual (OneFormVal 𝔤)} {B C C' : ℝ → Torus2 → OneFormVal 𝔤}
    {H H' : ℝ → Torus2 → V}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1)
    (hB : IsDeterministicBackground S κ T B₀ B)
    (hCs : SmoothOnPrefix T C) (hCs' : SmoothOnPrefix T C')
    (hHs : SmoothOnPrefix T H) (hHs' : SmoothOnPrefix T H')
    (hC : deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤)
    (hC' : deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C' < ⊤)
    (hH : deterministicContinuityNorm (higgsAct S) B T κ H < ⊤)
    (hH' : deterministicContinuityNorm (higgsAct S) B T κ H' < ⊤) :
    ∃ P : ℝ, 0 < P ∧ ∀ t ∈ Ioc 0 T,
      let δ := firstJetMixed (oneFormAct S.bracket) B t 0 (C - C') +
        firstJetMixed (higgsAct S) B t κ (H - H')
      δ ≠ ⊤ ∧ ∀ s ∈ Ioc 0 t, ∀ x,
        ‖(C - C') s x‖ ≤ δ.toReal * s ^ (-(0 : ℝ)) ∧
        ‖(H - H') s x‖ ≤ δ.toReal * s ^ (-(κ / 2)) ∧
        ‖connectionDifferenceForce S B C C' H H' s x‖ ≤
          (P * (2 * δ.toReal)) * s ^ (-(1 / 2 + κ)) ∧
        ‖higgsDifferenceForce S B C C' H H' s x‖ ≤
          (P * (2 * δ.toReal)) * s ^ (-(1 / 2 + κ)) := by
  let aC := oneFormAct S.bracket
  let aH := higgsAct S
  let LC := aC.toContinuousBilinearMap
  let LH := S.ρStar.toContinuousLinearMap
  let dC (s : ℝ) := covLapFirstOrder LC (B s)
  let dH (s : ℝ) := covLapFirstOrder LH (B s)
  let zC (s : ℝ) (x : Torus2) :=
    covLapDivergencePotential LC (B s) x - curvatureHeatPotential S S.bracket (B s) x
  let zH (s : ℝ) := covLapDivergencePotential LH (B s)
  let FC := connectionDifferenceForce S B C C' H H'
  let FH := higgsDifferenceForce S B C C' H H'
  have hBs : SmoothOnPrefix T B := hB.1.2.1.1
  obtain ⟨MC, hMC, hCfin, hCJ⟩ := firstJet_pair_bounds aC hT hBs hCs hCs' hC hC'
  obtain ⟨MH, hMH, hHfin, hHJ⟩ := firstJet_pair_bounds aH hT hBs hHs hHs' hH hH'
  obtain ⟨KC, hKC, hCb⟩ := exists_connection_prefix_coefficients S hκ hκ' hT hT₁ hB
  have hDiv := background_divCurvature_prefix S hB
  obtain ⟨KH, hKH, hHb⟩ := exists_weighted_covLapDivergenceCoefficients LH hκ hT hB.1.2.1 hDiv
  obtain ⟨K, hK, hNL⟩ := nonlinear_force_diff_prefix S hκ hκ'
  let M := MC + MH
  let P := 1 + 3 * (KC + KH) + K * (4 * M + 3 * M ^ 2)
  have hM : 0 ≤ M := add_nonneg hMC hMH
  have hP : 0 < P := by dsimp only [P]; positivity
  refine ⟨P, hP, fun t ht => ?_⟩
  let δ := firstJetMixed aC B t 0 (C - C') + firstJetMixed aH B t κ (H - H')
  have hδ : δ ≠ ⊤ := ((add_le_add (firstJetMixed_mono aC ht.2)
    (firstJetMixed_mono aH ht.2)).trans_lt (ENNReal.add_lt_top.mpr ⟨hCfin, hHfin⟩)).ne
  have ht₁ := ht.2.trans hT₁
  have hsub : Ioc (0 : ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  have hsub' := prod_mono hsub (Subset.rfl : (univ : Set (Fin 2 → ℝ)) ⊆ univ)
  let d := 2 * δ.toReal
  have hd : 0 ≤ d := mul_nonneg zero_le_two ENNReal.toReal_nonneg
  have hCv := pointwise_of_firstJetMixed_le aC ht.1 (hBs.mono hsub') ((hCs.sub hCs').mono hsub')
    hδ (show firstJetMixed aC B t 0 (C - C') ≤ δ from le_self_add)
  have hHv := pointwise_of_firstJetMixed_le aH ht.1 (hBs.mono hsub') ((hHs.sub hHs').mono hsub')
    hδ (show firstJetMixed aH B t κ (H - H') ≤ δ from le_add_self)
  have hForces (s : ℝ) (hs : s ∈ Ioc 0 t) (x : Torus2) :
      ‖FC s x‖ ≤ (P * d) * s ^ (-(1 / 2 + κ)) ∧
      ‖FH s x‖ ≤ (P * d) * s ^ (-(1 / 2 + κ)) := by
    have hsT := hsub hs
    have hs₁ := hs.2.trans ht₁
    have hc := double_firstJet_bounds hs.1 ENNReal.toReal_nonneg aC (hCv s hs x)
    have hh := double_firstJet_bounds hs.1 ENNReal.toReal_nonneg aH (hHv s hs x)
    have hc₀ : ‖(C - C') s x‖ ≤ d * s ^ (-(0 : ℝ)) := by simpa using hc.1
    have hc₁ (j : Fin 2) : ‖covD aC (B s) j ((C - C') s) x‖ ≤ d * s ^ (-(1 / 2 : ℝ)) := by
      simpa using hc.2.1 j
    have hA := (contDiff_torusLift_slice hBs hsT).of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))
    have hcs := (contDiff_torusLift_slice hCs hsT).of_le (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))
    have hcs' := (contDiff_torusLift_slice hCs' hsT).of_le (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))
    have hhs := (contDiff_torusLift_slice hHs hsT).of_le (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))
    have hhs' := (contDiff_torusLift_slice hHs' hsT).of_le (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))
    have hCM : MC ≤ M := le_add_of_nonneg_right hMH
    have hHM : MH ≤ M := le_add_of_nonneg_left hMC
    have hNC₀ := (hCJ s hsT x).1.trans (mul_le_mul_of_nonneg_right hCM
      (Real.rpow_nonneg hs.1.le _))
    have hNC₁ := (hCJ s hsT x).2.trans (mul_le_mul_of_nonneg_right hCM
      (Real.rpow_nonneg hs.1.le _))
    have hNH₀ := (hHJ s hsT x).1.trans (mul_le_mul_of_nonneg_right hHM
      (Real.rpow_nonneg hs.1.le _))
    have hNH₁ := (hHJ s hsT x).2.trans (mul_le_mul_of_nonneg_right hHM
      (Real.rpow_nonneg hs.1.le _))
    obtain ⟨hnc, hnh⟩ := hNL hA hcs hcs' hhs hhs' hs.1 hs₁ hM hd x
      (by simpa using hNC₀) (by simpa using hNC₁) hNH₀ hNH₁
      (by simpa using hc.2.2.1) (by simpa using hc.2.2.2) hh.2.2.1 hh.2.2.2
    have hlc := firstOrderForce_le_prefix aC (D := dC s) (Z := zC s)
      (β := 1 / 2 + κ) hs.1 hs₁ hKC hd (a := κ / 2) (b := (1 + κ) / 2)
      (c := 1 / 2) (e := 0) (by linarith) (by linarith)
      (hCb s hsT x).1 (hCb s hsT x).2 hc₀ hc₁
    have hlh := firstOrderForce_le_prefix aH (D := dH s) (Z := zH s)
      (β := 1 / 2 + κ) hs.1 hs₁ hKH hd (a := κ / 2) (b := κ)
      (c := (1 + κ) / 2) (e := κ / 2) (by linarith) (by linarith)
      (fun j => unweight_prefix hs.1 ((hHb s hsT x).1 j))
      (unweight_prefix hs.1 (hHb s hsT x).2) hh.1 hh.2.1
    exact ⟨norm_add_forces_le_prefix hs.1 hd (le_add_of_nonneg_right hKH) hlc hnc,
      norm_add_forces_le_prefix hs.1 hd (le_add_of_nonneg_left hKC) hlh hnh⟩
  refine ⟨hδ, fun s hs x => ⟨?_, (hHv s hs x).1, hForces s hs x⟩⟩
  change ‖(C - C') s x‖ ≤ δ.toReal * s ^ (-(0 : ℝ))
  simpa only [zero_div] using (hCv s hs x).1

private theorem systemDifference_classical_data (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B C C' : ℝ → Torus2 → OneFormVal 𝔤} {H H' : ℝ → Torus2 → V}
    {H₀ : TestDual V} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hSol : IsDeterministicSystemSol S T B C H H₀)
    (hSol' : IsDeterministicSystemSol S T B C' H' H₀) :
    let FC := connectionDifferenceForce S B C C' H H'
    let FH := higgsDifferenceForce S B C C' H H'
    IsClassicalSolOn (fun s f x =>
      (∑ j, torusPartial j (torusPartial j f) x) + FC s x) (Ioc 0 T) (C - C') ∧
    IsClassicalSolOn (fun s f x =>
      (∑ j, torusPartial j (torusPartial j f) x) + FH s x) (Ioc 0 T) (H - H') := by
  let aC := oneFormAct S.bracket
  let aH := higgsAct S
  let LC := aC.toContinuousBilinearMap
  let LH := S.ρStar.toContinuousLinearMap
  let dC (s : ℝ) := covLapFirstOrder LC (B s)
  let dH (s : ℝ) := covLapFirstOrder LH (B s)
  let zC (s : ℝ) (x : Torus2) :=
    covLapDivergencePotential LC (B s) x - curvatureHeatPotential S S.bracket (B s) x
  let zH (s : ℝ) := covLapDivergencePotential LH (B s)
  let NC (s : ℝ) := deterministicConnectionForce S (B s) (C s) (H s)
  let NC' (s : ℝ) := deterministicConnectionForce S (B s) (C' s) (H' s)
  let NH (s : ℝ) := deterministicHiggsForce S (B s) (C s) (H s)
  let NH' (s : ℝ) := deterministicHiggsForce S (B s) (C' s) (H' s)
  let FC := connectionDifferenceForce S B C C' H H'
  let FH := higgsDifferenceForce S B C C' H H'
  have hBs : SmoothOnPrefix T B := hB.1
  obtain ⟨_, hCe, hHe, hC₀, hH₀⟩ := (isDeterministicSystemSol_iff_isExpanded S hB).mp hSol
  obtain ⟨_, hCe', hHe', hC₀', hH₀'⟩ :=
    (isDeterministicSystemSol_iff_isExpanded S hB).mp hSol'
  have hCeq : IsClassicalSolOn (fun s f x =>
      (∑ j, torusPartial j (torusPartial j f) x) + FC s x) (Ioc 0 T) (C - C') :=
    classical_firstOrder_diff aC (D := dC) (Z := zC) (N := NC) (N' := NC')
      hCe hCe' (fun s hs f x hf =>
        covLapCurv_eq_flat_add_firstOrderForce S ((contDiff_torusLift_slice hBs hs).of_le
          (by simp)) hf x)
  have hHeq : IsClassicalSolOn (fun s f x =>
      (∑ j, torusPartial j (torusPartial j f) x) + FH s x) (Ioc 0 T) (H - H') :=
    classical_firstOrder_diff aH (D := dH) (Z := zH) (N := NH) (N' := NH')
      hHe hHe' (fun s hs f x hf =>
        covLap_eq_flat_add_firstOrderForce LH ((contDiff_torusLift_slice hBs hs).of_le
          (by simp)) hf x)
  exact ⟨hCeq, hHeq⟩

private theorem continuousOn_connectionDifferenceForce (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B C C' : ℝ → Torus2 → OneFormVal 𝔤} {H H' : ℝ → Torus2 → V}
    (hBs : SmoothOnPrefix T B) (hCs : SmoothOnPrefix T C) (hCs' : SmoothOnPrefix T C')
    (hHs : SmoothOnPrefix T H) (hHs' : SmoothOnPrefix T H') :
    ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) =>
      connectionDifferenceForce S B C C' H H' z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ) := by
  let aC := oneFormAct S.bracket
  let LC := aC.toContinuousBilinearMap
  let dC (s : ℝ) := covLapFirstOrder LC (B s)
  let zC (s : ℝ) (x : Torus2) :=
    covLapDivergencePotential LC (B s) x - curvatureHeatPotential S S.bracket (B s) x
  have hNC := (continuousOn_systemNonlinearForces S hBs hCs hHs).1
  have hNC' := (continuousOn_systemNonlinearForces S hBs hCs' hHs').1
  have hLC := firstOrderForce_continuous_coefficients LC hBs
  have hLinear := continuousOn_firstOrderForce aC (B := B) (u := C - C')
    (D := dC) (Z := zC) hBs (hCs.sub hCs') hLC.1
    (hLC.2.sub (continuousOn_curvatureHeatPotential_prefix S hBs))
  exact hLinear.add (hNC.sub hNC')

private theorem continuousOn_higgsDifferenceForce (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B C C' : ℝ → Torus2 → OneFormVal 𝔤} {H H' : ℝ → Torus2 → V}
    (hBs : SmoothOnPrefix T B) (hCs : SmoothOnPrefix T C) (hCs' : SmoothOnPrefix T C')
    (hHs : SmoothOnPrefix T H) (hHs' : SmoothOnPrefix T H') :
    ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) =>
      higgsDifferenceForce S B C C' H H' z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ) := by
  let LH := S.ρStar.toContinuousLinearMap
  have hNH := (continuousOn_systemNonlinearForces S hBs hCs hHs).2
  have hNH' := (continuousOn_systemNonlinearForces S hBs hCs' hHs').2
  have hLH := firstOrderForce_continuous_coefficients LH hBs
  have hLinear := continuousOn_firstOrderForce (higgsAct S) (B := B) (u := H - H')
    (D := fun s => covLapFirstOrder LH (B s)) (Z := fun s => covLapDivergencePotential LH (B s))
    hBs (hHs.sub hHs') hLH.1 hLH.2
  exact hLinear.add (hNH.sub hNH')

private theorem exists_firstJetMixed_le_of_flatWeakZero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {κ a : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (ha : 0 ≤ a) (ha' : a < 1) :
    ∃ Q : ℝ, 0 < Q ∧
    ∀ {t T R P M : ℝ}, 0 < t → t ≤ T → t ≤ 1 → 0 ≤ R → 0 ≤ P → 0 ≤ M →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤} {u F : ℝ → Torus2 → E},
      SmoothOnPrefix T B →
      IsClassicalSolOn (fun s f x =>
        (∑ j, torusPartial j (torusPartial j f) x) + F s x) (Ioc 0 T) u →
      ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => F z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ) →
      HasWeakInitialTrace T u 0 →
      (∀ s ∈ Ioc 0 t, ∀ x, ‖u s x‖ ≤ M * s ^ (-a)) →
      (∀ s ∈ Ioc 0 t, ∀ x, ‖F s x‖ ≤ P * s ^ (-(1 / 2 + κ))) →
      (∀ s ∈ Ioc 0 t, ∀ x (j : Fin 2) (v : E),
        ‖act (B s x j) v‖ ≤ (R * s ^ (-(κ / 2))) * ‖v‖) →
      firstJetMixed act B t (2 * a) u ≤
        ENNReal.ofReal (3 * ((1 + R) * (Q * P * t ^ (1 / 2 - κ)))) := by
  obtain ⟨Q, hQ, hHeat⟩ := exists_flatZeroTrace_value_firstJet_le (E := E)
    (a := a) (β := 1 / 2 + κ) ha ha' (by linarith) (by linarith)
  refine ⟨Q, hQ, ?_⟩
  intro t T R P M ht htT ht₁ hR hP hM B u F hB hu hF hTrace hValue hForce hAct
  have htime : Ioc (0 : ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right htT
  have hsub := prod_mono htime
    (Subset.rfl : (univ : Set (Fin 2 → ℝ)) ⊆ univ)
  refine firstJetMixed_le_of_flat_prefix act hκ' (mul_nonneg zero_le_two ha) ht ht₁
    (mul_nonneg hQ.le hP) hR (hB.mono hsub) (hu.1.mono hsub) hAct (fun s hs x => ?_)
  have h := (hHeat ht ht₁ (classical_mono_prefix htT hu) (hF.mono hsub)
    (weakTrace_mono_prefix htT hTrace) hM hP hValue hForce s hs x).2
  rwa [show 1 - (1 / 2 + κ) = 1 / 2 - κ by ring] at h

/-- Internal (uniqueness companion). Short-prefix weighted stability for differences with
common weak Higgs and uniform connection traces. Only the first two word orders enter. -/
theorem exists_deterministicSystem_difference_firstJet_prefix_le (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} {B₀ : TestDual (OneFormVal 𝔤)} {B C C' : ℝ → Torus2 → OneFormVal 𝔤}
    {H H' : ℝ → Torus2 → V} {H₀ : TestDual V}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1)
    (hB : IsDeterministicBackground S κ T B₀ B)
    (hSol : IsDeterministicSystemSol S T B C H H₀)
    (hSol' : IsDeterministicSystemSol S T B C' H' H₀)
    (hC : deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤)
    (hC' : deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C' < ⊤)
    (hH : deterministicContinuityNorm (higgsAct S) B T κ H < ⊤)
    (hH' : deterministicContinuityNorm (higgsAct S) B T κ H' < ⊤) :
    ∃ D : ℝ, 0 < D ∧ ∀ t ∈ Ioc 0 T,
      let J := fun (u : ℝ → Torus2 → OneFormVal 𝔤) =>
        ∑ j : Fin 2, weightedDerivativeMixedNorm (oneFormAct S.bracket) B t ⊤ ⊤
          (fun s => s ^ (((j : ℕ) : ℝ) / 2)) u j
      let P := fun (u : ℝ → Torus2 → V) =>
        ∑ j : Fin 2, weightedDerivativeMixedNorm (higgsAct S) B t ⊤ ⊤
          (fun s => s ^ ((((j : ℕ) : ℝ) + κ) / 2)) u j
      let diff := J (C - C') + P (H - H')
      diff ≤ ENNReal.ofReal (D * t ^ (1 / 2 - κ)) * diff := by
  let aC := oneFormAct S.bracket
  let aH := higgsAct S
  let LH := S.ρStar.toContinuousLinearMap
  have hBs : SmoothOnPrefix T B := hB.1.2.1.1
  have hCs := hSol.2.1.1
  have hCs' := hSol'.2.1.1
  have hHs := hSol.2.2.1.1
  have hHs' := hSol'.2.2.1.1
  obtain ⟨hCeq, hHeq⟩ := systemDifference_classical_data S hB.1.2.1 hSol hSol'
  have hFC := continuousOn_connectionDifferenceForce S hBs hCs hCs' hHs hHs'
  have hFH := continuousOn_higgsDifferenceForce S hBs hCs hCs' hHs hHs'
  have hCt : HasWeakInitialTrace T (C - C') 0 := by
    simpa only [sub_self] using weakTrace_sub_prefix
      (weakTrace_of_uniform_prefix hSol.2.2.2.1) (weakTrace_of_uniform_prefix hSol'.2.2.2.1)
      hCs hCs'
  have hHt : HasWeakInitialTrace T (H - H') 0 := by
    simpa only [sub_self] using weakTrace_sub_prefix hSol.2.2.2.2 hSol'.2.2.2.2 hHs hHs'
  obtain ⟨P, hP, hBounds⟩ := exists_systemDifferenceForce_prefix_bounds S hκ hκ' hT hT₁ hB
    hCs hCs' hHs hHs' hC hC' hH hH'
  obtain ⟨QC, hQC, hHeatC⟩ := exists_firstJetMixed_le_of_flatWeakZero aC
    (a := 0) hκ hκ' le_rfl (by norm_num)
  obtain ⟨QH, hQH, hHeatH⟩ := exists_firstJetMixed_le_of_flatWeakZero aH
    (a := κ / 2) hκ hκ' (by positivity) (by linarith)
  have hDiv := background_divCurvature_prefix S hB
  obtain ⟨L, hL, hBg⟩ := exists_weighted_norm_ymFlow hκ hT hB.1.2.1 hDiv
  let R := (2 * ‖S.bracket.toContinuousBilinearMap‖ + ‖LH‖) * L
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  let D := 6 * (1 + R) * (QC + QH) * P
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨D, hD, fun t ht => ?_⟩
  let δ := firstJetMixed aC B t 0 (C - C') + firstJetMixed aH B t κ (H - H')
  obtain ⟨hδ, hSize⟩ := hBounds t ht
  have ht₁ := ht.2.trans hT₁
  have hsub : Ioc (0 : ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  let d := 2 * δ.toReal
  have hd : 0 ≤ d := mul_nonneg zero_le_two ENNReal.toReal_nonneg
  have hBg' (s : ℝ) (hs : s ∈ Ioc 0 t) (x : Torus2) (j : Fin 2) :
      ‖B s x j‖ ≤ L * s ^ (-(κ / 2)) :=
    (PiLp.norm_apply_le (B s x) j).trans (unweight_prefix hs.1 (hBg s (hsub hs) x))
  have hActC (s : ℝ) (hs : s ∈ Ioc 0 t) (x : Torus2) (j : Fin 2) (v : OneFormVal 𝔤) :
      ‖aC (B s x j) v‖ ≤ (R * s ^ (-(κ / 2))) * ‖v‖ := by
    refine (norm_oneFormAct_bracket_prefix S (B s x j) v).trans ?_
    dsimp only [R]
    rw [mul_assoc (2 * ‖S.bracket.toContinuousBilinearMap‖ + ‖LH‖)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (le_add_of_nonneg_right (ContinuousLinearMap.opNorm_nonneg LH))
        (hBg' s hs x j) (norm_nonneg _) (by positivity)) (norm_nonneg v)
  have hActH (s : ℝ) (hs : s ∈ Ioc 0 t) (x : Torus2) (j : Fin 2) (v : V) :
      ‖aH (B s x j) v‖ ≤ (R * s ^ (-(κ / 2))) * ‖v‖ := by
    refine (LH.le_opNorm₂ (B s x j) v).trans ?_
    dsimp only [R]
    rw [mul_assoc (2 * ‖S.bracket.toContinuousBilinearMap‖ + ‖LH‖)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (le_add_of_nonneg_left (by positivity)) (hBg' s hs x j)
        (norm_nonneg _) (by positivity)) (norm_nonneg v)
  have hc := hHeatC ht.1 ht.2 ht₁ hR (mul_nonneg hP.le hd) ENNReal.toReal_nonneg
    hBs hCeq hFC hCt (fun r hr y => (hSize r hr y).1) (fun r hr y => (hSize r hr y).2.2.1) hActC
  have hh := hHeatH ht.1 ht.2 ht₁ hR (mul_nonneg hP.le hd) ENNReal.toReal_nonneg
    hBs hHeq hFH hHt (fun r hr y => (hSize r hr y).2.1) (fun r hr y => (hSize r hr y).2.2.2) hActH
  rw [mul_zero] at hc
  rw [show 2 * (κ / 2) = κ by ring] at hh
  have hGoal : δ ≤ ENNReal.ofReal (D * t ^ (1 / 2 - κ)) * δ := by
    have htime : 0 ≤ t ^ (1 / 2 - κ) := Real.rpow_nonneg ht.1.le _
    have hnc : 0 ≤ 3 * ((1 + R) * (QC * (P * d) * t ^ (1 / 2 - κ))) := by positivity
    have hnh : 0 ≤ 3 * ((1 + R) * (QH * (P * d) * t ^ (1 / 2 - κ))) := by positivity
    refine (add_le_add hc hh).trans_eq ?_
    have hRewrite : ENNReal.ofReal (D * t ^ (1 / 2 - κ)) * δ =
        ENNReal.ofReal (D * t ^ (1 / 2 - κ) * δ.toReal) := by
      rw [ENNReal.ofReal_mul (mul_nonneg hD.le htime),
        ENNReal.ofReal_toReal hδ]
    rw [← ENNReal.ofReal_add hnc hnh, hRewrite]
    congr 1
    dsimp only [D, d]
    ring
  simpa only [δ, firstJetMixed, add_zero, aC, aH] using hGoal

/-- Internal (uniqueness companion). The weighted first-jet contraction gives equality on
a positive prefix for two solutions with the same initial data and finite continuity norms. -/
theorem exists_deterministicSystem_eqOn_short_prefix (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} {B₀ : TestDual (OneFormVal 𝔤)} {B C C' : ℝ → Torus2 → OneFormVal 𝔤}
    {H H' : ℝ → Torus2 → V} {H₀ : TestDual V}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1)
    (hB : IsDeterministicBackground S κ T B₀ B)
    (hSol : IsDeterministicSystemSol S T B C H H₀)
    (hSol' : IsDeterministicSystemSol S T B C' H' H₀)
    (hC : deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤)
    (hC' : deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C' < ⊤)
    (hH : deterministicContinuityNorm (higgsAct S) B T κ H < ⊤)
    (hH' : deterministicContinuityNorm (higgsAct S) B T κ H' < ⊤) :
    ∃ t₀ ∈ Ioo 0 T, ∀ t ∈ Ioc 0 t₀, C t = C' t ∧ H t = H' t := by
  obtain ⟨D, _, hEstimate⟩ :=
    exists_deterministicSystem_difference_firstJet_prefix_le S hκ hκ' hT hT₁ hB
      hSol hSol' hC hC' hH hH'
  have hγ : 0 < 1 / 2 - κ := sub_pos.mpr hκ'
  have hlim : Tendsto (fun t : ℝ => D * t ^ (1 / 2 - κ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.zero_rpow hγ.ne', mul_zero] using
      ((Real.continuousAt_rpow_const 0 (1 / 2 - κ) (.inr hγ.le)).tendsto.const_mul D).mono_left
        nhdsWithin_le_nhds
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), D * t ^ (1 / 2 - κ) < 1 :=
    hlim (Iio_mem_nhds zero_lt_one)
  obtain ⟨ε, hε, hεsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
  let t₀ := min T ε / 2
  have ht₀pos : 0 < t₀ := half_pos (lt_min hT hε)
  have ht₀lt : t₀ < T := (half_lt_self (lt_min hT hε)).trans_le (min_le_left T ε)
  have ht₀ : t₀ ∈ Ioc 0 T := ⟨ht₀pos, ht₀lt.le⟩
  have hfactor : ENNReal.ofReal (D * t₀ ^ (1 / 2 - κ)) < 1 :=
    ENNReal.ofReal_lt_one.mpr (hεsmall ⟨ht₀pos, (half_lt_self (lt_min hT hε)).trans_le
      (min_le_right T ε)⟩)
  let actC := oneFormAct S.bracket
  let actH := higgsAct S
  have hBs := (isDeterministicBackground_mono_horizon hB ht₀pos ht₀.2).1.2.1.1
  have hSol₀ := isDeterministicSystemSol_mono_horizon hSol ht₀pos ht₀.2
  have hSol₀' := isDeterministicSystemSol_mono_horizon hSol' ht₀pos ht₀.2
  obtain ⟨_, _, hCfin, _⟩ := firstJet_pair_bounds actC ht₀pos hBs hSol₀.2.1.1 hSol₀'.2.1.1
    ((deterministicContinuityNorm_mono_horizon actC B 0 C ht₀.2).trans_lt hC)
    ((deterministicContinuityNorm_mono_horizon actC B 0 C' ht₀.2).trans_lt hC')
  obtain ⟨_, _, hHfin, _⟩ := firstJet_pair_bounds actH ht₀pos hBs hSol₀.2.2.1.1 hSol₀'.2.2.1.1
    ((deterministicContinuityNorm_mono_horizon actH B κ H ht₀.2).trans_lt hH)
    ((deterministicContinuityNorm_mono_horizon actH B κ H' ht₀.2).trans_lt hH')
  let diff := firstJetMixed actC B t₀ 0 (C - C') + firstJetMixed actH B t₀ κ (H - H')
  have hfin : diff ≠ ⊤ := (ENNReal.add_lt_top.mpr ⟨hCfin, hHfin⟩).ne
  have hcontract : diff ≤ ENNReal.ofReal (D * t₀ ^ (1 / 2 - κ)) * diff := by
    simpa only [diff, actC, actH, firstJetMixed, add_zero] using hEstimate t₀ ht₀
  have hzero : diff = 0 := by
    by_contra hne
    have hlt := ENNReal.mul_lt_mul_left hne hfin hfactor
    rw [one_mul] at hlt
    exact (not_lt_of_ge hcontract) hlt
  have hCzero : firstJetMixed actC B t₀ 0 (C - C') ≤ 0 := le_self_add.trans hzero.le
  have hHzero : firstJetMixed actH B t₀ κ (H - H') ≤ 0 := le_add_self.trans hzero.le
  have hCpt := pointwise_of_firstJetMixed_le actC ht₀pos hBs (hSol₀.2.1.1.sub hSol₀'.2.1.1)
    (by simp) hCzero
  have hHpt := pointwise_of_firstJetMixed_le actH ht₀pos hBs (hSol₀.2.2.1.1.sub hSol₀'.2.2.1.1)
    (by simp) hHzero
  refine ⟨t₀, ⟨ht₀pos, ht₀lt⟩, fun t ht => ⟨?_, ?_⟩⟩
  · funext x
    simpa only [ENNReal.toReal_zero, zero_mul, Pi.sub_apply, norm_le_zero_iff, sub_eq_zero]
      using (hCpt t ht x).1
  · funext x
    simpa only [ENNReal.toReal_zero, zero_mul, Pi.sub_apply, norm_le_zero_iff, sub_eq_zero]
      using (hHpt t ht x).1

end YangMillsGlobal.Proofs

end
