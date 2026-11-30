/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Deterministic.System
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Gauge.TraceTransfer
import YangMillsGlobal.Heat.RoughCoefficientBounds
import YangMillsGlobal.Heat.RoughEvolution
import YangMillsGlobal.Heat.PositiveTimeParametrix
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel

/-! # Decay of the forced Higgs field from a weak zero trace

The positive-time flat Duhamel formula and the weak initial trace give uniform
decay for the forced scalar equation in `Yang-Mills_Global.tex`
(L6894–6896, L7054–7057, L7170–7175).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Topology

namespace YangMillsGlobal.Proofs

private abbrev TraceTimeSpace := ℝ × (Fin 2 → ℝ)

section FlatHeat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private noncomputable def traceField {I : Set ℝ} {f : ℝ → Torus2 → E}
    (hf : ContinuousOn (fun q : TraceTimeSpace => f q.1 (torusProj q.2)) (I ×ˢ univ))
    (s : ℝ) : C(Torus2, E) := by
  classical
  exact if hs : s ∈ I then
    (⟨fun q : I × Torus2 => f q.1 q.2, continuous_torusLift_slab hf⟩ : C(I × Torus2, E)).curry
      ⟨s, hs⟩
  else 0

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem traceField_apply {I : Set ℝ} {f : ℝ → Torus2 → E}
    (hf : ContinuousOn (fun q : TraceTimeSpace => f q.1 (torusProj q.2)) (I ×ˢ univ))
    {s : ℝ} (hs : s ∈ I) (x : Torus2) : traceField hf s x = f s x := by
  rw [traceField, dite_eq_left hs]
  rfl

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem continuousOn_traceField {I : Set ℝ} {f : ℝ → Torus2 → E}
    (hf : ContinuousOn (fun q : TraceTimeSpace => f q.1 (torusProj q.2)) (I ×ˢ univ)) :
    ContinuousOn (traceField hf) I := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine (⟨_, continuous_torusLift_slab hf⟩ : C(I × Torus2, E)).curry.continuous.congr ?_
  intro s
  change _ = traceField hf (s : ℝ)
  rw [traceField, dite_eq_left s.property]

private theorem continuousOn_of_positive_trace_slabs {F : Type*} [TopologicalSpace F]
    {T : ℝ} {f : TraceTimeSpace → F}
    (hf : ∀ a, 0 < a → a < T → ContinuousOn f (Icc a T ×ˢ univ)) :
    ContinuousOn f (Ioc 0 T ×ˢ univ) := by
  intro q hq
  obtain ⟨a, ha, haq⟩ := exists_between hq.1.1
  have hNear : {p : TraceTimeSpace | a < p.1} ∈ 𝓝 q :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds haq
  apply (continuousWithinAt_inter hNear).mp
  exact (hf a ha (haq.trans_le hq.1.2) q ⟨⟨haq.le, hq.1.2⟩, hq.2⟩).mono
    fun _ hp => ⟨⟨hp.2.le, hp.1.1.2⟩, hp.1.2⟩

private theorem hasDerivAt_traceField_of_eval {a t s : ℝ} {U V : ℝ → C(Torus2, E)}
    (hs : s ∈ Ioo a t) (hU : ContinuousOn U (Icc a t)) (hV : ContinuousOn V (Icc a t))
    (hD : ∀ r ∈ Ioo a t, ∀ x : Torus2, HasDerivAt (fun q => U q x) (V r x) r) :
    HasDerivAt U (V s) s := by
  let W := IccExtend (hs.1.trans hs.2).le (Set.domRestrict (Icc a t) V)
  have hW : Continuous W := (continuousOn_iff_continuous_domRestrict.mp hV).Icc_extend'
  have hWV {r : ℝ} (hr : r ∈ Icc a t) : W r = V r := by
    rw [show W = IccExtend _ _ from rfl, IccExtend_of_mem _ _ hr]
    rfl
  rw [← hWV (Ioo_subset_Icc_self hs)]
  apply ((intervalIntegral.integral_hasDerivAt_right (hW.intervalIntegrable a s)
    hW.stronglyMeasurable.stronglyMeasurableAtFilter hW.continuousAt).const_add (U a))
    |>.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
  ext x
  let ev : C(Torus2, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ x
  have hI : IntervalIntegrable (fun q => ev (W q)) volume a r :=
    (ev.continuous.comp hW).intervalIntegrable a r
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1.le
    (ev.continuous.comp_continuousOn (hU.mono (Icc_subset_Icc_right hr.2.le)))
    (fun q (hq : q ∈ Ioo a r) => by
      have hq' : q ∈ Ioo a t := ⟨hq.1, hq.2.trans hr.2⟩
      rw [hWV (Ioo_subset_Icc_self hq')]
      exact hD q hq' x) hI
  rw [ev.intervalIntegral_comp_comm (hW.intervalIntegrable a r)] at h
  rw [ContinuousMap.add_apply]
  change U r x = U a x + ev (∫ q in a..r, W q)
  rw [show ev (∫ q in a..r, W q) = U r x - U a x from h]
  abel

private noncomputable def traceHeatOperator (i : Option (Fin 2)) (r : ℝ) :
    C(Torus2, E) →L[ℝ] C(Torus2, E) :=
  i.elim (flatHeatEvolution (Real.toNNReal r)) (fun j => flatHeatEvolutionPartial j r)

private theorem traceHeatOperator_bounds (i : Option (Fin 2)) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ r, 0 < r →
        ‖traceHeatOperator (E := E) i r‖ ≤ C * r ^ (-(i.elim 0 fun _ => 1 / 2) : ℝ)) ∧
      Continuous (fun p : Ioi (0 : ℝ) × C(Torus2, E) => traceHeatOperator i p.1 p.2) := by
  cases i with
  | none =>
    refine ⟨1, zero_le_one, fun r _ => ?_, ?_⟩
    · simpa only [traceHeatOperator, Option.elim_none, neg_zero, Real.rpow_zero, mul_one]
        using norm_flatHeatEvolution_le_one (E := E) (Real.toNNReal r)
    · exact continuous_flatHeatEvolution_apply.comp
        ((continuous_real_toNNReal.comp (continuous_subtype_val.comp continuous_fst)).prodMk
          continuous_snd)
  | some j =>
    obtain ⟨C, hC, hB⟩ := exists_norm_flatHeatEvolutionPartial_le (E := E) j
    exact ⟨C, hC, hB, continuous_flatHeatEvolutionPartial_apply j⟩

omit [CompleteSpace E] in
private theorem tendsto_trace_restart_integral {T t : ℝ} (ht : 0 < t)
    (f : ℝ → C(Torus2, E)) (hf : IntervalIntegrable f volume 0 t) :
    Tendsto (fun a => ∫ s in a..t, f s) (𝓝[Ioc 0 T] 0) (𝓝 (∫ s in 0..t, f s)) := by
  have hc : ContinuousOn (fun a => ∫ s in a..t, f s) (Icc 0 t) := by
    rw [← uIcc_of_le ht.le]
    apply intervalIntegral.continuousOn_primitive_interval_left
    rw [uIcc_of_le ht.le, IntegrableOn, ← restrict_Ioc_eq_restrict_Icc]
    exact hf.1
  have he : Icc (0 : ℝ) t ∈ 𝓝[Ioc 0 T] (0 : ℝ) := by
    filter_upwards [eventually_mem_nhdsWithin (s := Ioc (0 : ℝ) T),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with a ha hat
    exact ⟨ha.1.le, hat.le⟩
  exact (hc 0 ⟨le_rfl, ht.le⟩).mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr he))

private theorem exists_flatHeat_row_lag_bound {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Icc 0 (t / 2), ∀ z : Torus2,
      ‖torusHeatKernel (t - a) z - torusHeatKernel t z‖ ≤ C * a := by
  let L (q : TraceTimeSpace) := torusHeatKernel q.1 (torusProj q.2)
  have hD (r : ℝ) (hr : 0 < r) (y : Fin 2 → ℝ) :
      HasDerivAt (fun s => torusHeatKernel s (torusProj y)) (fderiv ℝ L (r, y) (1, 0)) r := by
    have h := (contDiffOn_torusHeatKernel_lift.differentiableOn (by simp) (r, y)
      ⟨hr, mem_univ _⟩).differentiableAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
        ⟨hr, mem_univ _⟩)
    exact h.hasFDerivAt.comp_hasDerivAt r
      (HasDerivAt.prodMk (hasDerivAt_id' r) (hasDerivAt_const r y))
  have hc : ContinuousOn (fun q : TraceTimeSpace =>
      deriv (fun s => torusHeatKernel s (torusProj q.2)) q.1)
      (Icc (t / 2) t ×ˢ univ) := by
    have h := contDiffOn_torusHeatKernel_lift.continuousOn_fderiv_of_isOpen
      (isOpen_Ioi.prod isOpen_univ) (by simp)
    refine ((h.clm_apply (continuousOn_const (c := ((1, 0) : TraceTimeSpace)))).mono
      (prod_mono (fun r (hr : r ∈ Icc (t / 2) t) => (half_pos ht).trans_le hr.1)
        Subset.rfl)).congr ?_
    intro q hq
    exact (hD q.1 ((half_pos ht).trans_le hq.1.1) q.2).deriv
  obtain ⟨C, hC, hBound⟩ := exists_bound_torusLift_slab
    (f := fun r z => deriv (fun s => torusHeatKernel s z) r) hc
  refine ⟨C, hC, fun a ha z => ?_⟩
  obtain ⟨y, rfl⟩ := torusProj_surjective z
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun r (hr : r ∈ Icc (t / 2) t) => (hD r ((half_pos ht).trans_le hr.1) y).differentiableAt)
    (fun r hr => hBound r hr (torusProj y)) (convex_Icc _ _)
    (show t ∈ Icc (t / 2) t from ⟨by linarith, le_rfl⟩)
    (show t - a ∈ Icc (t / 2) t from ⟨by linarith [ha.2], sub_le_self _ ha.1⟩)
  simpa only [sub_sub_cancel_left, norm_neg, Real.norm_of_nonneg ha.1] using h

private theorem tendsto_flatHeat_restart_of_weakZero {κ T t M : ℝ}
    (ht : 0 < t) (hκ : κ / 2 < 1) (u : ℝ → Torus2 → E) (U : ℝ → C(Torus2, E))
    (hU : ∀ a ∈ Ioc 0 T, ∀ y, U a y = u a y)
    (hTrace : HasWeakInitialTrace T u (0 : TestDual E))
    (hSize : ∀ a ∈ Ioc 0 T, ∀ y, ‖u a y‖ ≤ M * a ^ (-(κ / 2))) (x : Torus2) :
    Tendsto (fun a => flatHeatEvolution (Real.toNNReal (t - a)) (U a) x)
      (𝓝[Ioc 0 T] 0) (𝓝 0) := by
  obtain ⟨C, hC, hLag⟩ := exists_flatHeat_row_lag_bound ht
  obtain ⟨z, hz⟩ := torusProj_surjective x
  let φ : testFunctions := ⟨fun y => torusHeatKernel t (x - y), by
    change ContDiff ℝ (⊤ : ℕ∞) ((fun y => torusHeatKernel t (x - y)) ∘ torusProj)
    have hProj (y : Fin 2 → ℝ) : torusProj (z - y) = x - torusProj y := by
      rw [← hz]
      ext j
      exact AddCircle.coe_sub (2 * Real.pi) (z j) (y j)
    have hMap : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin 2 → ℝ => (t, z - y)) :=
      contDiff_const.prodMk (contDiff_const.sub contDiff_id)
    have h := contDiffOn_univ.mp (contDiffOn_torusHeatKernel_lift.comp hMap.contDiffOn
      (fun _ _ => ⟨ht, mem_univ _⟩))
    simpa only [Function.comp_def, hProj] using h⟩
  have hWeak : Tendsto (fun a => ∫ y, (φ : Torus2 → ℝ) y • U a y)
      (𝓝[Ioc 0 T] 0) (𝓝 0) := by
    refine (hTrace φ).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin (s := Ioc (0 : ℝ) T)] with a ha
    simp only [hU a ha]
  have hErr : Tendsto (fun a => flatHeatEvolution (Real.toNNReal (t - a)) (U a) x -
      ∫ y, (φ : Torus2 → ℝ) y • U a y) (𝓝[Ioc 0 T] 0) (𝓝 0) := by
    let L := C * M * (volume : Measure Torus2).real univ
    refine squeeze_zero_norm' (a := fun a : ℝ => L * a ^ (1 - κ / 2)) ?_ ?_
    · filter_upwards [eventually_mem_nhdsWithin (s := Ioc (0 : ℝ) T),
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos ht))] with a ha hat
      have hta : 0 < t - a := by linarith only [ht, show a < t / 2 from hat]
      have hnonneg : 0 ≤ C * a := mul_nonneg hC ha.1.le
      have hInt (r : ℝ) (hr : 0 < r) :
          Integrable (fun y => torusHeatKernel r (x - y) • U a y) :=
        (((continuous_torusHeatKernel hr).comp (continuous_const.sub continuous_id)).smul
          (U a).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
      change ‖flatHeatEvolution (Real.toNNReal (t - a)) (U a) x -
        ∫ y, torusHeatKernel t (x - y) • U a y‖ ≤ _
      rw [flatHeatEvolution_apply_pos_kernel_sub (by rwa [Real.coe_toNNReal _ hta.le]),
        Real.coe_toNNReal _ hta.le, ← integral_sub (hInt _ hta) (hInt _ ht)]
      simp_rw [← sub_smul]
      calc
        _ ≤ ((C * a) * (M * a ^ (-(κ / 2)))) * (volume : Measure Torus2).real univ := by
          apply norm_integral_le_of_norm_le_const
          exact Eventually.of_forall fun y => by
            rw [norm_smul, hU a ha y]
            exact mul_le_mul (hLag a ⟨ha.1.le, hat.le⟩ (x - y)) (hSize a ha y)
              (norm_nonneg _) hnonneg
        _ = L * a ^ (1 - κ / 2) := by
          rw [sub_eq_add_neg, Real.rpow_add ha.1, Real.rpow_one]
          dsimp only [L]
          ring
    · have hp : 0 < 1 - κ / 2 := sub_pos.mpr hκ
      have hc : Continuous (fun a : ℝ => L * a ^ (1 - κ / 2)) :=
        continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr hp.le))
      simpa only [Real.zero_rpow hp.ne', mul_zero] using
        (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  simpa only [sub_add_cancel, zero_add] using hErr.add hWeak

private theorem flatHeat_trace_restart {T a t : ℝ} (ha : 0 < a) (hat : a < t) (ht : t ≤ T)
    {u : ℝ → Torus2 → E} (U : ℝ → C(Torus2, E))
    (P : Option (Fin 2) → ℝ → C(Torus2, E))
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : TraceTimeSpace => u q.1 (torusProj q.2))
      (Ioc 0 T ×ˢ univ))
    (hU : ∀ s ∈ Ioc 0 T, ∀ x, U s x = u s x)
    (hUc : ContinuousOn U (Ioc 0 T)) (hPc : ContinuousOn (P none) (Ioc 0 T))
    {p : Fin 2 → ℝ → Torus2 → E}
    (hp : ∀ j, ContDiffOn ℝ 2 (fun q : TraceTimeSpace => p j q.1 (torusProj q.2))
      (Icc a t ×ˢ univ))
    (hP : ∀ j, ∀ s ∈ Icc a t, ∀ x, P (some j) s x = p j s x)
    (hEq : ∀ s ∈ Ioo a t, ∀ x, HasDerivAt (fun r => u r x)
      ((∑ j : Fin 2, torusPartial j (torusPartial j (u s)) x) +
        (P none s x + ∑ j : Fin 2, torusPartial j (p j s) x)) s) :
    U t = flatHeatEvolution (Real.toNNReal (t - a)) (U a) +
      ∑ i, ∫ s in a..t, traceHeatOperator i (t - s) (P i s) := by
  have hsub : Icc a t ⊆ Ioc 0 T := fun _ h => ⟨ha.trans_le h.1, h.2.trans ht⟩
  have hu₂ := (hu.of_le (show (2 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)).mono
    (prod_mono hsub Subset.rfl)
  have hj (j : Fin 2) := contDiffOn_torusPartial_lift (f := p j) hat (m := 1)
    (by simpa only [one_add_one_eq_two] using hp j) j
  let J (j : Fin 2) := traceField (f := fun s => torusPartial j (p j s)) (hj j).continuousOn
  have hJ (j : Fin 2) (s : ℝ) (hs : s ∈ Icc a t) (x : Torus2) :
      J j s x = torusPartial j (p j s) x := traceField_apply _ hs x
  let F (s : ℝ) := P none s + ∑ j, J j s
  have hFc : ContinuousOn F (Icc a t) := (hPc.mono hsub).add
    (continuousOn_finsetSum _ fun j _ =>
      continuousOn_traceField (f := fun s => torusPartial j (p j s)) (hj j).continuousOn)
  let lap (s : ℝ) (x : Torus2) := ∑ j : Fin 2, torusPartial j (torusPartial j (u s)) x
  have hL (j : Fin 2) := contDiffOn_torusPartial_lift (f := u) hat (m := 1)
    (by simpa only [one_add_one_eq_two] using hu₂) j
  have hLap : ContinuousOn (fun q : TraceTimeSpace => lap q.1 (torusProj q.2))
      (Icc a t ×ˢ univ) :=
    continuousOn_finsetSum _ fun j _ =>
      (contDiffOn_torusPartial_lift (f := fun s => torusPartial j (u s)) hat (m := 0)
        (by simpa only [zero_add] using hL j) j).continuousOn
  let V (s : ℝ) := traceField hLap s + F s
  have hV (s : ℝ) (hs : s ∈ Icc a t) (x : Torus2) :
      V s x = lap s x + (P none s x + ∑ j, torusPartial j (p j s) x) := by
    simp only [V, F, ContinuousMap.add_apply, ContinuousMap.sum_apply,
      traceField_apply hLap hs, hJ _ _ hs]
  have hDeriv (s : ℝ) (hs : s ∈ Ioo a t) : HasDerivAt U (V s) s := by
    refine hasDerivAt_traceField_of_eval (V := V) hs (hUc.mono hsub)
      ((continuousOn_traceField hLap).add hFc) ?_
    intro r hr x
    rw [hV r (Ioo_subset_Icc_self hr)]
    apply (hEq r hr x).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with q hq
    exact hU q (hsub (Ioo_subset_Icc_self hq)) x
  have hSp (s : ℝ) (hs : s ∈ Ioo a t) : ContDiff ℝ 2 (U s ∘ torusProj) := by
    have hs' := Ioo_subset_Icc_self hs
    rw [show (U s : Torus2 → E) = u s from funext (hU s (hsub hs'))]
    exact contDiff_torusLift_slice hu₂ hs'
  have hSol := flatHeatEvolution_duhamel hat.le (hUc.mono hsub) hFc hDeriv hSp
    (fun s hs x => by
      have hs' := Ioo_subset_Icc_self hs
      rw [show (U s : Torus2 → E) = u s from funext (hU s (hsub hs')), hV s hs' x]
      simp only [F, lap, ContinuousMap.add_apply, ContinuousMap.sum_apply, hJ _ _ hs'])
  rw [hSol, Fintype.sum_option]
  congr 1
  let H (s : ℝ) := flatHeatEvolution (E := E) (Real.toNNReal (t - s))
  have hInt (g : ℝ → C(Torus2, E)) (hg : ContinuousOn g (Icc a t)) :
      IntervalIntegrable (fun s => H s (g s)) volume a t :=
    intervalIntegrable_flatHeatEvolution_delay (by rwa [uIcc_of_le hat.le])
  have hIc (j : Fin 2) := hInt (J j)
    (continuousOn_traceField (f := fun s => torusPartial j (p j s)) (hj j).continuousOn)
  have hParts (j : Fin 2) : (∫ s in a..t, H s (J j s)) =
      ∫ s in a..t, traceHeatOperator (some j) (t - s) (P (some j) s) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hat.le
    intro s hs
    have hs' := Ioo_subset_Icc_self hs
    have hsp : ContDiff ℝ 1 (P (some j) s ∘ torusProj) := by
      rw [show (P (some j) s : Torus2 → E) = p j s from funext (hP j s hs')]
      exact (contDiff_torusLift_slice (hp j) hs').of_le one_le_two
    have hJ' : J j s = ⟨torusPartial j (P (some j) s), continuous_torusPartial hsp j⟩ := by
      ext x
      change J j s x = torusPartial j (P (some j) s) x
      simpa only [show (P (some j) s : Torus2 → E) = p j s from funext (hP j s hs')]
        using hJ j s hs' x
    have hlag := sub_pos.mpr hs.2
    change H s (J j s) = traceHeatOperator (some j) (t - s) (P (some j) s)
    rw [hJ', show H s = flatHeatEvolution (Real.toNNReal (t - s)) from rfl,
      flatHeatEvolution_torusPartial_eq j (by rwa [Real.coe_toNNReal _ hlag.le]) _ hsp]
    simp only [traceHeatOperator, Option.elim_some, Real.coe_toNNReal _ hlag.le]
  change (∫ s in a..t, H s (F s)) = _
  simp only [F, map_add, map_sum]
  have hIsum : IntervalIntegrable (fun s => ∑ j, H s (J j s)) volume a t := by
    have hSum : (∑ j : Fin 2, fun s => H s (J j s)) = (fun s => ∑ j, H s (J j s)) := by
      funext s
      rw [Finset.sum_apply]
    rw [← hSum]
    exact IntervalIntegrable.sum Finset.univ (fun j _ => hIc j)
  rw [intervalIntegral.integral_add (hInt _ (hPc.mono hsub)) hIsum,
    intervalIntegral.integral_finsetSum (fun j _ => hIc j)]
  simp only [hParts, traceHeatOperator, Option.elim_none, H]

private theorem flat_trace_eq_volterra {κ T M t : ℝ}
    (hT : 0 < T) (ht : t ∈ Ioc 0 T) (hκ : κ / 2 < 1)
    (u : ℝ → Torus2 → E) (U : ℝ → C(Torus2, E))
    (hU : ∀ s ∈ Ioc 0 T, ∀ x, U s x = u s x)
    (hTrace : HasWeakInitialTrace T u (0 : TestDual E))
    (hSize : ∀ s ∈ Ioc 0 T, ∀ x, ‖u s x‖ ≤ M * s ^ (-(κ / 2)))
    (P : Option (Fin 2) → ℝ → C(Torus2, E))
    (hI : ∀ i, IntervalIntegrable (fun s => traceHeatOperator i (t - s) (P i s)) volume 0 t)
    (hRestart : ∀ r, 0 < r → r < t →
      U t = flatHeatEvolution (Real.toNNReal (t - r)) (U r) +
        ∑ i, ∫ s in r..t, traceHeatOperator i (t - s) (P i s)) (x : Torus2) :
    u t x = (∑ i, roughHeatVolterraIntegral (traceHeatOperator i) (P i) t) x := by
  let Z (i : Option (Fin 2)) := roughHeatVolterraIntegral (traceHeatOperator i) (P i) t
  let J (i : Option (Fin 2)) (r : ℝ) := ∫ s in r..t, traceHeatOperator i (t - s) (P i s)
  have hIntLimit (i : Option (Fin 2)) : Tendsto
      (J i) (𝓝[Ioc 0 T] 0) (𝓝 (Z i)) :=
    tendsto_trace_restart_integral ht.1 _ (hI i)
  have hEval : Tendsto (fun r => (∑ i, J i r) x) (𝓝[Ioc 0 T] 0) (𝓝 ((∑ i, Z i) x)) :=
    ((continuous_eval_const x).tendsto (∑ i, Z i)).comp
    (tendsto_finsetSum Finset.univ fun i _ => hIntLimit i)
  have hLim := (tendsto_flatHeat_restart_of_weakZero ht.1 hκ u U hU hTrace hSize x).add hEval
  have hConst : Tendsto (fun _ : ℝ => u t x) (𝓝[Ioc 0 T] 0) (𝓝 ((∑ i, Z i) x)) := by
    simp only [zero_add] at hLim
    refine hLim.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin (s := Ioc (0 : ℝ) T),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.1)] with r hr hrt
    have h := congrArg (fun g : C(Torus2, E) => g x) (hRestart r hr.1 hrt)
    simpa only [J, ContinuousMap.add_apply, hU t ht x] using h.symm
  have : NeBot (𝓝[Ioc (0 : ℝ) T] 0) := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [closure_Ioc hT.ne]
    exact ⟨le_rfl, hT.le⟩
  exact tendsto_nhds_unique tendsto_const_nhds hConst

private theorem exists_decay_of_flat_trace_restart {κ T M γ : ℝ}
    (hT : 0 < T) (hT₁ : T ≤ 1) (hκ : κ / 2 < 1)
    (u : ℝ → Torus2 → E) (U : ℝ → C(Torus2, E))
    (hU : ∀ s ∈ Ioc 0 T, ∀ x, U s x = u s x)
    (hTrace : HasWeakInitialTrace T u (0 : TestDual E))
    (hSize : ∀ s ∈ Ioc 0 T, ∀ x, ‖u s x‖ ≤ M * s ^ (-(κ / 2)))
    (P : Option (Fin 2) → ℝ → C(Torus2, E)) (b m : Option (Fin 2) → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hm : ∀ i, 0 ≤ m i)
    (hab : ∀ i, (i.elim 0 (fun _ => 1 / 2) : ℝ) + b i < 1)
    (hγ : ∀ i, γ ≤ 1 - (i.elim 0 (fun _ => 1 / 2) : ℝ) - b i)
    (hPc : ∀ i, ContinuousOn (P i) (Ioc 0 T))
    (hPn : ∀ i, ∀ s ∈ Ioc 0 T, ‖P i s‖ ≤ m i * s ^ (-b i))
    (hRestart : ∀ t ∈ Ioc 0 T, ∀ r, 0 < r → r < t →
      U t = flatHeatEvolution (Real.toNNReal (t - r)) (U r) +
        ∑ i, ∫ s in r..t, traceHeatOperator i (t - s) (P i s)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Ioc 0 T, ∀ x, ‖u t x‖ ≤ K * t ^ γ := by
  classical
  let a (i : Option (Fin 2)) : ℝ := i.elim 0 fun _ => 1 / 2
  have ha (i : Option (Fin 2)) : 0 ≤ a i := by cases i <;> norm_num [a]
  choose D hD hK hKc using fun i : Option (Fin 2) => traceHeatOperator_bounds (E := E) i
  let k (i : Option (Fin 2)) := D i * m i * roughVolterraConstant (a i) (b i)
  have hk (i : Option (Fin 2)) : 0 ≤ k i :=
    mul_nonneg (mul_nonneg (hD i) (hm i)) (roughVolterraConstant_nonneg _ _)
  have hVol (i : Option (Fin 2)) := continuousOn_norm_roughHeatVolterraIntegral
    (X := C(Torus2, E)) (a := a i) (b := b i) (C := D i) (M := m i) (T := T)
    (traceHeatOperator i) (P i) (ha i) (hb i) (hab i) (hD i) (hm i)
    (hKc i) (hPc i) (hK i) (hPn i)
  refine ⟨∑ i, k i, Finset.sum_nonneg fun i _ => hk i, fun t ht x => ?_⟩
  have hI (i : Option (Fin 2)) := (hVol i).2 t ⟨ht.1.le, ht.2⟩
  let Z (i : Option (Fin 2)) := roughHeatVolterraIntegral (traceHeatOperator i) (P i) t
  calc
    ‖u t x‖ = ‖(∑ i, Z i) x‖ := congrArg norm
      (flat_trace_eq_volterra hT ht hκ u U hU hTrace hSize P (fun i => (hI i).1) (hRestart t ht) x)
    _ ≤ ‖∑ i, Z i‖ := (∑ i, Z i).norm_coe_le_norm x
    _ ≤ ∑ i, ‖Z i‖ := norm_sum_le _ _
    _ ≤ ∑ i, k i * t ^ γ := Finset.sum_le_sum fun i _ => by
      have hBound : ‖Z i‖ ≤ k i * t ^ (1 - a i - b i) :=
        (hI i).2.trans_eq (mul_right_comm (D i * m i) _ _)
      exact hBound.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge ht.1 (ht.2.trans hT₁) (hγ i)) (hk i))
    _ = _ := (Finset.sum_mul _ _ _).symm

end FlatHeat

section Coefficients

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem exists_trace_weighted_covDivCurvature
    (S : YMHSetting n 𝔤 V) {κ T : ℝ} {B₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsDeterministicBackground S κ T B₀ B) :
    ∃ C : ℝ, ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      t ^ ((2 + κ) / 2) * ‖covDivCurvature S (B t) x‖ ≤ C := by
  let L (j : Fin 2) := ⨆ t ∈ Ioc 0 T, ⨆ x : Torus2,
    ENNReal.ofReal (t ^ (1 + κ / 2)) *
      ‖covD S.bracket (B t) j (fun y => curvature S (B t) y 0 1) x‖ₑ
  have hL (j : Fin 2) : L j ≠ ⊤ := ne_of_lt ((Finset.single_le_sum
    (f := L) (fun i _ => bot_le (a := L i)) (Finset.mem_univ j)).trans_lt hB.2.2)
  refine ⟨(L 1).toReal + (L 0).toReal, fun t ht x => ?_⟩
  let D (j : Fin 2) := covD S.bracket (B t) j (fun y => curvature S (B t) y 0 1) x
  have hD (j : Fin 2) : t ^ (1 + κ / 2) * ‖D j‖ ≤ (L j).toReal := by
    have hd : ENNReal.ofReal (t ^ (1 + κ / 2) * ‖D j‖) ≤ L j := by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), ofReal_norm]
      exact le_iSup_of_le t (le_iSup_of_le ht (le_iSup (fun y =>
        ENNReal.ofReal (t ^ (1 + κ / 2)) *
          ‖covD S.bracket (B t) j (fun z => curvature S (B t) z 0 1) y‖ₑ) x))
    simpa only [ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg ht.1.le _) (norm_nonneg _))]
      using ENNReal.toReal_mono (hL j) hd
  have hDiv : ‖covDivCurvature S (B t) x‖ ≤ ‖D 1‖ + ‖D 0‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, covDivCurvature_apply_zero,
      covDivCurvature_apply_one, norm_neg]
    change ‖D 1‖ ^ 2 + ‖D 0‖ ^ 2 ≤ _
    nlinarith [norm_nonneg (D 0), norm_nonneg (D 1)]
  rw [show (2 + κ) / 2 = 1 + κ / 2 by ring]
  exact (mul_le_mul_of_nonneg_left hDiv (Real.rpow_nonneg ht.1.le _)).trans (by
    rw [mul_add]
    exact add_le_add (hD 1) (hD 0))

end Coefficients

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (L6894–6896, L7054–7057, L7170–7175).
Restart the flat equation, integrate the divergence term by parts and remove the
homogeneous restart using the weak zero trace and a separated flat heat row. -/
theorem exists_deterministicForcedHiggs_uniformDecay_of_weakZero
    (S : YMHSetting n 𝔤 V) {κ T β M A : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1)
    (hβ₀ : 0 ≤ β) (hβ : β < 1) (hM : 0 ≤ M) (hA : 0 ≤ A)
    {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsDeterministicBackground S κ T B₀ B) {u G : ℝ → Torus2 → V}
    (hu : IsClassicalSolOn (fun t f x => covLap (higgsAct S) (B t) f x + G t x)
      (Ioc 0 T) u)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => G z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hTrace : HasWeakInitialTrace T u (0 : TestDual V))
    (huSize : ∀ t ∈ Ioc 0 T, ∀ x, ‖u t x‖ ≤ M * t ^ (-(κ / 2)))
    (hGSize : ∀ t ∈ Ioc 0 T, ∀ x, ‖G t x‖ ≤ A * t ^ (-β)) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ t ∈ Ioc 0 T, ∀ x, ‖u t x‖ ≤ K * t ^ (min (1 / 2 - κ) (1 - β)) := by
  classical
  let act := S.ρStar.toContinuousLinearMap
  let d (j : Fin 2) (s : ℝ) := covLapFirstOrder act (B s) j
  let c (s : ℝ) := covLapDivergencePotential act (B s)
  let p (j : Fin 2) (s : ℝ) (x : Torus2) := d j s x (u s x)
  let f (s : ℝ) (x : Torus2) := c s x (u s x) + G s x
  have hFlow : IsYMFlowOn S (Ioc 0 T) B := hB.1.2.1
  obtain ⟨C, hC, hCo⟩ := exists_weighted_covLapDivergenceCoefficients act hκ hT hFlow
    (exists_trace_weighted_covDivCurvature S hB)
  have hd (j : Fin 2) := contDiffOn_covLapFirstOrder_lift act hFlow.1 j
  have hp (j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : TraceTimeSpace => p j q.1 (torusProj q.2)) (Ioc 0 T ×ˢ univ) :=
    (hd j).clm_apply hu.1
  have hc : ContinuousOn (fun q : TraceTimeSpace => c q.1 (torusProj q.2)) (Ioc 0 T ×ˢ univ) := by
    apply continuousOn_of_positive_trace_slabs
    intro a ha haT
    have hsub : Icc a T ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
      prod_mono (fun _ hs => ⟨ha.trans_le hs.1, hs.2⟩) Subset.rfl
    have hZ := contDiffOn_covLapZerothOrder_lift act haT (m := 0)
      ((hFlow.1.of_le (by simp : (0 : ℕ∞ω) + 1 ≤ (⊤ : ℕ∞))).mono hsub)
    have hD (j : Fin 2) := contDiffOn_torusPartial_lift (f := d j) haT (m := 0)
      (((hd j).of_le (by simp : (0 : ℕ∞ω) + 1 ≤ (⊤ : ℕ∞))).mono hsub) j
    exact hZ.continuousOn.sub (continuousOn_finsetSum _ fun j _ => (hD j).continuousOn)
  have hf : ContinuousOn (fun q : TraceTimeSpace => f q.1 (torusProj q.2)) (Ioc 0 T ×ˢ univ) :=
    (hc.clm_apply hu.1.continuousOn).add hG.continuousOn
  let U := traceField (f := u) hu.1.continuousOn
  let P : Option (Fin 2) → ℝ → C(Torus2, V)
    | none => traceField (f := f) hf
    | some j => traceField (f := p j) (hp j).continuousOn
  have hU (s : ℝ) (hs : s ∈ Ioc 0 T) (x : Torus2) : U s x = u s x :=
    traceField_apply _ hs x
  have hP0 (s : ℝ) (hs : s ∈ Ioc 0 T) (x : Torus2) : P none s x = f s x :=
    traceField_apply hf hs x
  have hPj (j : Fin 2) (s : ℝ) (hs : s ∈ Ioc 0 T) (x : Torus2) : P (some j) s x = p j s x :=
    traceField_apply (hp j).continuousOn hs x
  have hPc (i : Option (Fin 2)) : ContinuousOn (P i) (Ioc 0 T) := by
    cases i with
    | none => exact continuousOn_traceField hf
    | some j => exact continuousOn_traceField (hp j).continuousOn
  have hProd (s : ℝ) (hs : s ∈ Ioc 0 T) (x : Torus2) (w : ℝ) (L : V →L[ℝ] V)
      (hL : s ^ w * ‖L‖ ≤ C) : ‖L (u s x)‖ ≤ C * M * s ^ (-(w + κ / 2)) := by
    have hInv : s ^ (-w) * s ^ w = 1 := by
      rw [← Real.rpow_add hs.1, neg_add_cancel, Real.rpow_zero]
    have hCoeff := mul_le_mul_of_nonneg_left hL (Real.rpow_nonneg hs.1.le (-w))
    rw [← mul_assoc, hInv, one_mul] at hCoeff
    calc
      _ ≤ ‖L‖ * ‖u s x‖ := L.le_opNorm _
      _ ≤ (s ^ (-w) * C) * (M * s ^ (-(κ / 2))) :=
        mul_le_mul hCoeff (huSize s hs x) (norm_nonneg _)
          (mul_nonneg (Real.rpow_nonneg hs.1.le _) hC)
      _ = _ := by rw [neg_add, Real.rpow_add hs.1]; ring
  -- The two undifferentiated sources can share the larger of their singular exponents.
  let a (i : Option (Fin 2)) : ℝ := i.elim 0 fun _ => 1 / 2
  let b (i : Option (Fin 2)) : ℝ := i.elim (max (κ + κ / 2) β) fun _ => κ
  let m (i : Option (Fin 2)) : ℝ := i.elim (C * M + A) fun _ => C * M
  have hb (i : Option (Fin 2)) : 0 ≤ b i := by
    cases i with
    | none => exact hβ₀.trans (le_max_right _ _)
    | some j => exact hκ.le
  have hab (i : Option (Fin 2)) : a i + b i < 1 := by
    cases i with
    | none => simpa only [a, b, Option.elim_none, zero_add] using
        (max_lt (show κ + κ / 2 < 1 by linarith) hβ)
    | some j => dsimp only [a, b, Option.elim_some]; linarith
  have hm (i : Option (Fin 2)) : 0 ≤ m i := by
    cases i with
    | none => exact add_nonneg (mul_nonneg hC hM) hA
    | some j => exact mul_nonneg hC hM
  have hPn (i : Option (Fin 2)) (s : ℝ) (hs : s ∈ Ioc 0 T) :
      ‖P i s‖ ≤ m i * s ^ (-b i) := by
    apply (ContinuousMap.norm_le _ (mul_nonneg (hm i) (Real.rpow_nonneg hs.1.le _))).mpr
    intro x
    cases i with
    | none =>
      rw [hP0 s hs x]
      have h₁ := Real.rpow_le_rpow_of_exponent_ge hs.1 (hs.2.trans hT₁)
        (neg_le_neg (le_max_left (κ + κ / 2) β))
      have h₂ := Real.rpow_le_rpow_of_exponent_ge hs.1 (hs.2.trans hT₁)
        (neg_le_neg (le_max_right (κ + κ / 2) β))
      exact (norm_add_le _ _).trans ((add_le_add
        ((hProd s hs x κ (c s x) (hCo s hs x).2).trans
          (mul_le_mul_of_nonneg_left h₁ (mul_nonneg hC hM)))
        ((hGSize s hs x).trans (mul_le_mul_of_nonneg_left h₂ hA))).trans_eq (by
          simp only [m, b, Option.elim_none, add_mul]))
    | some j =>
      rw [hPj j s hs x]
      simpa only [m, b, Option.elim_some, show κ / 2 + κ / 2 = κ by ring] using
        hProd s hs x (κ / 2) (d j s x) ((hCo s hs x).1 j)
  let γ := min (1 / 2 - κ) (1 - β)
  have hγ (i : Option (Fin 2)) : γ ≤ 1 - a i - b i := by
    cases i with
    | none =>
      change min (1 / 2 - κ) (1 - β) ≤ 1 - 0 - max (κ + κ / 2) β
      rw [sub_zero, le_sub_comm]
      exact max_le (by linarith [min_le_left (1 / 2 - κ) (1 - β)])
        (by linarith [min_le_right (1 / 2 - κ) (1 - β)])
    | some j => simpa only [a, b, Option.elim_some, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring]
        using (min_le_left (1 / 2 - κ) (1 - β))
  refine exists_decay_of_flat_trace_restart hT hT₁ (by linarith) u U hU hTrace huSize
    P b m hb hm hab hγ hPc hPn ?_
  intro t ht r hr hrt
  have hsub : Icc r t ⊆ Ioc 0 T := fun _ hs => ⟨hr.trans_le hs.1, hs.2.trans ht.2⟩
  refine flatHeat_trace_restart hr hrt ht.2 U P hu.1 hU (continuousOn_traceField hu.1.continuousOn)
    (hPc none) (p := p) (fun j => ((hp j).of_le (by simp)).mono (prod_mono hsub Subset.rfl))
    (fun j s hs => hPj j s (hsub hs)) ?_
  intro s hs y
  have hsT := hsub (Ioo_subset_Icc_self hs)
  have hsInt : s ∈ interior (Ioc 0 T) := by
    rw [interior_Ioc]
    exact ⟨hr.trans hs.1, hs.2.trans_le ht.2⟩
  rw [hP0 s hsT y]
  apply (hu.2 s hsInt y).congr_deriv
  have hEq : covLap (higgsAct S) (B s) (u s) y =
      (∑ j, torusPartial j (torusPartial j (u s)) y) +
        (∑ j, torusPartial j (p j s) y) + c s y (u s y) :=
    covLap_eq_sum_torusPartial_divergence act
      (contDiff_torusLift_slice (hFlow.1.of_le (by simp)) hsT)
      (contDiff_torusLift_slice (hu.1.of_le (by simp)) hsT) y
  change covLap (higgsAct S) (B s) (u s) y + G s y = _
  rw [hEq]
  dsimp only [f]
  abel

/-- Internal (L7162–7177). The strong traces of the two linear Higgs propagations and the
uniform zero trace of their remainder give the total Higgs field its little negative Hölder
trace on the closed slab. -/
theorem exists_deterministicHiggs_contNegHolderOn_of_linearTraces
    (S : YMHSetting n 𝔤 V) {κ r T : ℝ} (hκ : 0 < κ)
    {B C : ℝ → Torus2 → OneFormVal 𝔤} {H Lrough Lreg : ℝ → Torus2 → V}
    {H₀ Hrough₀ Hreg₀ : TestDual V} {h₀ : Torus2 → V}
    (hSol : IsDeterministicSystemSol S T B C H H₀)
    (hSplit : IsHiggsDataSplit r H₀ h₀ Hrough₀) (hReg₀ : IsRepresentedBy Hreg₀ h₀)
    (hRough : IsCovHeatPropagation (higgsAct S) κ T B Hrough₀ Lrough)
    (hReg : IsCovHeatPropagation (higgsAct S) κ T B Hreg₀ Lreg)
    (hRem : HasUniformZeroInitialTrace T (higgsRemainder H Lrough Lreg)) :
    ∃ Hdist : ℝ → TestDual V, IsContNegHolderOn (-κ) (Icc 0 T) Hdist ∧
      Hdist 0 = H₀ ∧ ∀ t ∈ Ioc 0 T, IsRepresentedBy (Hdist t) (H t) := by
  have hα : -κ < 0 := neg_lt_zero.mpr hκ
  have hRepAdd {u v : TestDual V} {f g : Torus2 → V}
      (hu : IsRepresentedBy u f) (hv : IsRepresentedBy v g)
      (hf : Continuous f) (hg : Continuous g) : IsRepresentedBy (u + v) (f + g) := by
    intro φ
    simp only [LinearMap.add_apply, hu φ, hv φ, Pi.add_apply, smul_add]
    exact (integral_add (integrable_testFunction_smul φ (integrable_of_continuous_torus hf))
      (integrable_testFunction_smul φ (integrable_of_continuous_torus hg))).symm
  have hMemAdd {u v : TestDual V} (hu : u ∈ negHolderSpace (-κ))
      (hv : v ∈ negHolderSpace (-κ)) : u + v ∈ negHolderSpace (-κ) := by
    obtain ⟨hdu, f, F, hf, hF⟩ := hu
    obtain ⟨hdv, g, G, hg, hG⟩ := hv
    have hfc (j : ℕ) := continuous_of_continuous_comp_torusProj (hf j).1.continuous
    have hgc (j : ℕ) := continuous_of_continuous_comp_torusProj (hg j).1.continuous
    refine ⟨hdu.add hdv, f + g, F + G, fun j =>
      ⟨(hf j).1.add (hg j).1, hRepAdd (hf j).2 (hg j).2 (hfc j) (hgc j)⟩, ?_⟩
    have hSum : Tendsto (fun j => negHolderNorm (-κ) (u - F j) + negHolderNorm (-κ) (v - G j))
        atTop (𝓝 0) := by simpa only [add_zero] using hF.add hG
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum
      (fun _ => zero_le) fun j => ?_
    rw [Pi.add_apply, add_sub_add_comm]
    exact negHolderNorm_add_le_of_isDistribution hα
      (hdu.sub ((hf j).2.isDistribution (integrable_of_continuous_torus (hfc j))))
      (hdv.sub ((hg j).2.isDistribution (integrable_of_continuous_torus (hgc j))))
  obtain ⟨U, hU, hU₀, hUrep⟩ := hRough.2.1
  obtain ⟨W, hW, hW₀, hWrep⟩ := hReg.2.1
  have hTrace : IsContNegHolderOn (-κ) (Icc 0 T) (U + W) := by
    refine ⟨fun t ht => hMemAdd (hU.1 t ht) (hW.1 t ht), fun t ht => ?_⟩
    have hSum : Tendsto (fun s => negHolderNorm (-κ) (U s - U t) +
        negHolderNorm (-κ) (W s - W t)) (𝓝[Icc 0 T] t) (𝓝 0) := by
      simpa only [add_zero] using (hU.2 t ht).add (hW.2 t ht)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_mem_nhdsWithin] with s hs
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    exact negHolderNorm_add_le_of_isDistribution hα
      ((hU.1 s hs).1.sub (hU.1 t ht).1) ((hW.1 s hs).1.sub (hW.1 t ht).1)
  have hH := hSol.2.2.1.1.continuousOn
  have hLrough := hRough.1.1.continuousOn
  have hLreg := hReg.1.1.continuousOn
  let F := traceField hH
  let G (t : ℝ) := traceField hLrough t + traceField hLreg t
  have hRep (t : ℝ) (ht : t ∈ Ioc 0 T) : IsRepresentedBy ((U + W) t) (G t) := by
    have hEqRough : (traceField hLrough t : Torus2 → V) = Lrough t :=
      funext (traceField_apply hLrough ht)
    have hEqReg : (traceField hLreg t : Torus2 → V) = Lreg t :=
      funext (traceField_apply hLreg ht)
    exact hRepAdd (hEqRough.symm ▸ hUrep t ht) (hEqReg.symm ▸ hWrep t ht)
      (traceField hLrough t).continuous (traceField hLreg t).continuous
  have hEnorm : Tendsto (fun t => ‖F t - G t‖ₑ) (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
    apply hRem.congr'
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    simp only [F, G, ContinuousMap.enorm_eq_iSup_enorm, ContinuousMap.sub_apply,
      traceField_apply hH ht, traceField_apply hLrough ht,
      traceField_apply hLreg ht, higgsRemainder, regularHiggs, Pi.sub_apply, sub_add_eq_sub_sub]
  have hClose : Tendsto (fun t => ‖F t - G t‖) (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def, toReal_enorm, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal (a := 0) ENNReal.zero_ne_top).comp hEnorm
  obtain ⟨Hdist, hHdist, hHdist₀, hHrep⟩ :=
    RoughDeTurckResearch.exists_isContNegHolderOn_of_tendsto_norm_sub hα hSol.1.le
      hTrace hRep (continuousOn_traceField hH) hClose
  refine ⟨Hdist, hHdist, ?_, fun t ht => ?_⟩
  · rw [hHdist₀, Pi.add_apply, hU₀, hW₀, hReg₀.testDual_eq hSplit.2.1]
    abel
  · have hEq : (F t : Torus2 → V) = H t := funext (traceField_apply hH ht)
    rw [← hEq]
    exact hHrep t ht

end YangMillsGlobal.Proofs

end
