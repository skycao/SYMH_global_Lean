/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Deterministic.System
public import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.PositiveTimeKernel
import YangMillsGlobal.YMFlow.AdmissibleTimeScale
import YangMillsGlobal.YMFlow.FlatHeat.ConvolutionC1
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel
import YangMillsGlobal.YMFlow.FlatHeat.FirstJet

/-! # Flat heat estimates with weak zero initial trace

The positive-time Duhamel identity extends to time zero and controls the value and first
spatial jet, as used in `Yang-Mills_Global.tex` (L6921, L7054–7057).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace YangMillsGlobal.Proofs

section FlatHeat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private abbrev TimeSpace := ℝ × (Fin 2 → ℝ)

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem exists_flatTraceContinuousPath {I : Set ℝ} {f : ℝ → Torus2 → E}
    (hf : ContinuousOn (fun q : TimeSpace => f q.1 (torusProj q.2)) (I ×ˢ univ)) :
    ∃ U : ℝ → C(Torus2, E), ContinuousOn U I ∧
      ∀ s ∈ I, (U s : Torus2 → E) = f s := by
  classical
  let path := (⟨_, continuous_torusLift_slab hf⟩ : C(I × Torus2, E)).curry
  let U (s : ℝ) : C(Torus2, E) := if hs : s ∈ I then path ⟨s, hs⟩ else 0
  refine ⟨U, continuousOn_iff_continuous_domRestrict.mpr (path.continuous.congr ?_), ?_⟩
  · intro s
    change path s = U s
    simp only [U, dite_eq_left s.property]
  · intro s hs
    simp only [U, dite_eq_left hs]
    rfl

private theorem hasDerivAt_flatTraceContinuousPath {r t : ℝ} {U V : ℝ → C(Torus2, E)}
    (hU : ContinuousOn U (Icc r t)) (hV : ContinuousOn V (Icc r t))
    (hD : ∀ s ∈ Ioo r t, ∀ x : Torus2, HasDerivAt (fun q => U q x) (V s x) s)
    {s : ℝ} (hs : s ∈ Ioo r t) : HasDerivAt U (V s) s := by
  let W := IccExtend (hs.1.trans hs.2).le (Set.domRestrict (Icc r t) V)
  have hW : Continuous W := (continuousOn_iff_continuous_domRestrict.mp hV).Icc_extend'
  have hWV {q : ℝ} (hq : q ∈ Icc r t) : W q = V q := by
    rw [show W = IccExtend _ _ from rfl, IccExtend_of_mem _ _ hq]
    rfl
  rw [← hWV (Ioo_subset_Icc_self hs)]
  apply ((intervalIntegral.integral_hasDerivAt_right (hW.intervalIntegrable r s)
    hW.stronglyMeasurable.stronglyMeasurableAtFilter hW.continuousAt).const_add (U r))
      |>.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with q hq
  ext x
  let ev : C(Torus2, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ x
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hq.1.le
    (ev.continuous.comp_continuousOn (hU.mono (Icc_subset_Icc_right hq.2.le)))
    (fun p (hp : p ∈ Ioo r q) => by
      have hp' : p ∈ Ioo r t := ⟨hp.1, hp.2.trans hq.2⟩
      change HasDerivAt (fun q => U q x) (W p x) p
      rw [hWV (Ioo_subset_Icc_self hp')]
      exact hD p hp' x) ((ev.continuous.comp hW).intervalIntegrable r q)
  change (∫ p in r..q, ev (W p)) = U q x - U r x at h
  rw [ev.intervalIntegral_comp_comm (hW.intervalIntegrable r q)] at h
  change U q x = U r x + ev (∫ p in r..q, W p)
  rw [show ev (∫ p in r..q, W p) = U q x - U r x from h]
  abel

private theorem flatTrace_positive_restart {r t T : ℝ} (hr : 0 < r) (hrt : r < t) (ht : t ≤ T)
    {u F : ℝ → Torus2 → E} {U G : ℝ → C(Torus2, E)}
    (hu : IsClassicalSolOn (fun s v x =>
      (∑ j : Fin 2, torusPartial j (torusPartial j v) x) + F s x) (Ioc 0 T) u)
    (hUc : ContinuousOn U (Ioc 0 T)) (hGc : ContinuousOn G (Ioc 0 T))
    (hU : ∀ s ∈ Ioc 0 T, (U s : Torus2 → E) = u s)
    (hG : ∀ s ∈ Ioc 0 T, (G s : Torus2 → E) = F s) :
    U t = flatHeatOperator (t - r) (U r) + ∫ s in r..t, flatHeatOperator (t - s) (G s) := by
  have hsub : Icc r t ⊆ Ioc 0 T := fun _ hs => ⟨hr.trans_le hs.1, hs.2.trans ht⟩
  have hu₂ : ContDiffOn ℝ 2 (fun q : TimeSpace => u q.1 (torusProj q.2)) (Icc r t ×ˢ univ) :=
    (hu.1.of_le (by simp)).mono (prod_mono hsub Subset.rfl)
  let lap (s : ℝ) (x : Torus2) := ∑ j : Fin 2, torusPartial j (torusPartial j (u s)) x
  have hLap : ContinuousOn (fun q : TimeSpace => lap q.1 (torusProj q.2)) (Icc r t ×ˢ univ) := by
    refine continuousOn_finsetSum _ fun j _ => ?_
    have hj := contDiffOn_torusPartial_lift (f := u) hrt (m := 1)
      (by simpa only [one_add_one_eq_two] using hu₂) j
    exact (contDiffOn_torusPartial_lift (f := fun s => torusPartial j (u s)) hrt (m := 0)
      (by simpa only [zero_add] using hj) j).continuousOn
  obtain ⟨L, hLc, hL⟩ := exists_flatTraceContinuousPath hLap
  let V (s : ℝ) := L s + G s
  have hV (s : ℝ) (hs : s ∈ Icc r t) (x : Torus2) : V s x = lap s x + F s x := by
    rw [show V s x = L s x + G s x from rfl,
      congrFun (hL s hs) x, congrFun (hG s (hsub hs)) x]
  change U t = flatHeatEvolution (Real.toNNReal (t - r)) (U r) +
    ∫ s in r..t, flatHeatEvolution (Real.toNNReal (t - s)) (G s)
  refine flatHeatEvolution_duhamel hrt.le (hUc.mono hsub) (hGc.mono hsub)
    (fun s hs => hasDerivAt_flatTraceContinuousPath (V := V) (hUc.mono hsub)
      (hLc.add (hGc.mono hsub)) ?_ hs) ?_ ?_
  · intro s hs x
    rw [hV s (Ioo_subset_Icc_self hs)]
    have hs' : s ∈ interior (Ioc 0 T) := by
      rw [interior_Ioc]
      exact ⟨hr.trans hs.1, hs.2.trans_le ht⟩
    apply (hu.2 s hs' x).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with p hp
    exact congrFun (hU p (hsub (Ioo_subset_Icc_self hp))) x
  · intro s hs
    rw [hU s (hsub (Ioo_subset_Icc_self hs))]
    exact contDiff_torusLift_slice hu₂ (Ioo_subset_Icc_self hs)
  · intro s hs x
    have hs' := Ioo_subset_Icc_self hs
    rw [hV s hs']
    change lap s x + F s x = (∑ j : Fin 2, torusPartial j (torusPartial j (U s)) x) + G s x
    rw [congrFun (hG s (hsub hs')) x, hU s (hsub hs')]

private theorem exists_flatTrace_row_lag_bound {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Icc 0 (t / 2), ∀ z : Torus2,
      ‖torusHeatKernel (t - r) z - torusHeatKernel t z‖ ≤ C * r := by
  let L (q : TimeSpace) := torusHeatKernel q.1 (torusProj q.2)
  have hD (s : ℝ) (hs : 0 < s) (y : Fin 2 → ℝ) :
      HasDerivAt (fun q => torusHeatKernel q (torusProj y)) (fderiv ℝ L (s, y) (1, 0)) s := by
    have h := (contDiffOn_torusHeatKernel_lift.differentiableOn (by simp) (s, y)
      ⟨hs, mem_univ _⟩).differentiableAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
        ⟨hs, mem_univ _⟩)
    exact h.hasFDerivAt.comp_hasDerivAt s
      (HasDerivAt.prodMk (hasDerivAt_id' s) (hasDerivAt_const s y))
  have hc : ContinuousOn (fun q : TimeSpace =>
      deriv (fun s => torusHeatKernel s (torusProj q.2)) q.1) (Icc (t / 2) t ×ˢ univ) := by
    have h := contDiffOn_torusHeatKernel_lift.continuousOn_fderiv_of_isOpen
      (isOpen_Ioi.prod isOpen_univ) (by simp)
    refine ((h.clm_apply (continuousOn_const (c := ((1, 0) : TimeSpace)))).mono
      (prod_mono (fun s (hs : s ∈ Icc (t / 2) t) => (half_pos ht).trans_le hs.1)
        Subset.rfl)).congr ?_
    intro q hq
    exact (hD q.1 ((half_pos ht).trans_le hq.1.1) q.2).deriv
  obtain ⟨C, hC, hBound⟩ := exists_bound_torusLift_slab
    (f := fun s z => deriv (fun q => torusHeatKernel q z) s) hc
  refine ⟨C, hC, fun r hr z => ?_⟩
  obtain ⟨y, rfl⟩ := torusProj_surjective z
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s (hs : s ∈ Icc (t / 2) t) => (hD s ((half_pos ht).trans_le hs.1) y).differentiableAt)
    (fun s hs => hBound s hs (torusProj y)) (convex_Icc _ _)
    (show t ∈ Icc (t / 2) t from ⟨by linarith, le_rfl⟩)
    (show t - r ∈ Icc (t / 2) t from ⟨by linarith [hr.2], sub_le_self _ hr.1⟩)
  simpa only [sub_sub_cancel_left, norm_neg, Real.norm_of_nonneg hr.1] using h

private theorem tendsto_flatTrace_restart_of_weakZero {a T t M : ℝ}
    (ht : 0 < t) (ha : a < 1) {u : ℝ → Torus2 → E} {U : ℝ → C(Torus2, E)}
    (hU : ∀ r ∈ Ioc 0 T, (U r : Torus2 → E) = u r)
    (hTrace : HasWeakInitialTrace T u (0 : TestDual E))
    (hSize : ∀ r ∈ Ioc 0 T, ∀ y, ‖u r y‖ ≤ M * r ^ (-a)) (x : Torus2) :
    Tendsto (fun r => flatHeatOperator (t - r) (U r) x) (𝓝[Ioc 0 T] 0) (𝓝 0) := by
  obtain ⟨C, hC, hLag⟩ := exists_flatTrace_row_lag_bound ht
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
  have hWeak : Tendsto (fun r => ∫ y, (φ : Torus2 → ℝ) y • U r y)
      (𝓝[Ioc 0 T] 0) (𝓝 0) := by
    refine (hTrace φ).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin (s := Ioc (0 : ℝ) T)] with r hr
    simp only [congrFun (hU r hr)]
  have hErr : Tendsto (fun r => flatHeatOperator (t - r) (U r) x -
      ∫ y, (φ : Torus2 → ℝ) y • U r y) (𝓝[Ioc 0 T] 0) (𝓝 0) := by
    let L := C * M * (volume : Measure Torus2).real univ
    refine squeeze_zero_norm' (a := fun r : ℝ => L * r ^ (1 - a)) ?_ ?_
    · filter_upwards [eventually_mem_nhdsWithin (s := Ioc (0 : ℝ) T),
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos ht))] with r hr hrt
      have htr : 0 < t - r := by linarith only [ht, show r < t / 2 from hrt]
      have hInt (s : ℝ) (hs : 0 < s) :
          Integrable (fun y => torusHeatKernel s (x - y) • U r y) :=
        (((continuous_torusHeatKernel hs).comp (continuous_const.sub continuous_id)).smul
          (U r).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
      change ‖flatHeatEvolution (Real.toNNReal (t - r)) (U r) x -
        ∫ y, torusHeatKernel t (x - y) • U r y‖ ≤ _
      rw [flatHeatEvolution_apply_pos_kernel_sub (by rwa [Real.coe_toNNReal _ htr.le]),
        Real.coe_toNNReal _ htr.le, ← integral_sub (hInt _ htr) (hInt _ ht)]
      simp_rw [← sub_smul]
      calc
        _ ≤ ((C * r) * (M * r ^ (-a))) * (volume : Measure Torus2).real univ := by
          apply norm_integral_le_of_norm_le_const
          exact Eventually.of_forall fun y => by
            rw [norm_smul, congrFun (hU r hr) y]
            exact mul_le_mul (hLag r ⟨hr.1.le, hrt.le⟩ (x - y)) (hSize r hr y)
              (norm_nonneg _) (mul_nonneg hC hr.1.le)
        _ = L * r ^ (1 - a) := by
          rw [sub_eq_add_neg, Real.rpow_add hr.1, Real.rpow_one]
          dsimp only [L]
          ring
    · have hp : 0 < 1 - a := sub_pos.mpr ha
      have hc : Continuous (fun r : ℝ => L * r ^ (1 - a)) :=
        continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr hp.le))
      simpa only [Real.zero_rpow hp.ne', mul_zero] using
        (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  simpa only [sub_add_cancel, zero_add] using hErr.add hWeak

omit [CompleteSpace E] in
private theorem flatTrace_eq_integral_of_restarts {T t : ℝ} (hT : 0 < T) (ht : 0 < t)
    {f g : ℝ → E} {v : E} (hf : IntervalIntegrable f volume 0 t)
    (hg : Tendsto g (𝓝[Ioc 0 T] 0) (𝓝 0))
    (hRestart : ∀ r ∈ Ioo 0 t, v = g r + ∫ s in r..t, f s) :
    v = ∫ s in 0..t, f s := by
  have hC : ContinuousOn (fun r => ∫ s in r..t, f s) (Icc 0 t) := by
    rw [← uIcc_of_le ht.le]
    apply intervalIntegral.continuousOn_primitive_interval_left
    rw [uIcc_of_le ht.le, IntegrableOn, ← restrict_Ioc_eq_restrict_Icc]
    exact hf.1
  have hNear : ∀ᶠ r in 𝓝[Ioc 0 T] 0, r ∈ Ioo 0 t := by
    filter_upwards [eventually_mem_nhdsWithin (s := Ioc (0 : ℝ) T),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with r hr hrt
    exact ⟨hr.1, hrt⟩
  have hInt := (hC 0 ⟨le_rfl, ht.le⟩).mono_left
    (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (hNear.mono
      fun _ hr => Ioo_subset_Icc_self hr)))
  have hLim := hg.add hInt
  rw [zero_add] at hLim
  have : NeBot (𝓝[Ioc (0 : ℝ) T] 0) := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_Ioc hT.ne]
    exact ⟨le_rfl, hT.le⟩)
  exact tendsto_nhds_unique tendsto_const_nhds
    (hLim.congr' (hNear.mono fun r hr => (hRestart r hr).symm))

end FlatHeat

/-- Internal (L6921, L7054–7057). Identify the flat Volterra solution from its weak zero
trace and estimate its first jet with the same power as its value. -/
theorem exists_flatZeroTrace_value_firstJet_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {a β : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hβ : 0 ≤ β) (hβ' : β < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ {T : ℝ}, 0 < T → T ≤ 1 → ∀ {u F : ℝ → Torus2 → E},
      IsClassicalSolOn (fun t v x =>
        (∑ j : Fin 2, torusPartial j (torusPartial j v) x) + F t x) (Ioc 0 T) u →
      ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => F z.1 (torusProj z.2))
        (Ioc 0 T ×ˢ univ) →
      HasWeakInitialTrace T u (0 : TestDual E) →
      ∀ {M P : ℝ}, 0 ≤ M → 0 ≤ P →
        (∀ t ∈ Ioc 0 T, ∀ x, ‖u t x‖ ≤ M * t ^ (-a)) →
        (∀ t ∈ Ioc 0 T, ∀ x, ‖F t x‖ ≤ P * t ^ (-β)) →
        ∀ t ∈ Ioc 0 T, ∀ x,
          (∫ s in 0..t, ∫ y, torusHeatKernel (t - s) (x - y) • F s y) = u t x ∧
            ‖u t x‖ + Real.sqrt t * (∑ j : Fin 2, ‖torusPartial j (u t) x‖) ≤
              K * P * t ^ (1 - β) := by
  -- The fixed statement keeps both lower bounds. Integrability uses the upper bounds.
  have _ := ha
  have _ := hβ
  let _ : NormedSpace ℝ (torusC1Submodule E) := instNormedSpaceTorusC1
  -- Take the smoothing constant from the scalar kernel, independently of the target space.
  obtain ⟨C, hC, hKernel⟩ := exists_torusHeatJet_integral_derivative_le
  have hSmooth (r : ℝ) (hr : 0 < r) :
      ‖flatHeatSmoothing E r‖ ≤ 1 + C * r ^ (-(1 : ℝ) / 2) := by
    rw [flatHeatSmoothing_pos E hr]
    apply (norm_torusConvolutionToC1CLM_le _).trans
    apply max_le
    · simp only [torusHeatJet_value, Real.norm_of_nonneg (torusHeatKernel_pos hr _).le,
        integral_torusHeatKernel hr]
      exact le_add_of_nonneg_right (mul_nonneg hC (Real.rpow_nonneg hr.le _))
    · exact (hKernel ⟨r, hr⟩).trans (le_add_of_nonneg_left zero_le_one)
  obtain ⟨A₀, hA₀, hValueIntegral⟩ := exists_norm_volterraIntegral_le zero_lt_one hβ'
  obtain ⟨A₁, hA₁, hJetIntegral⟩ := exists_norm_volterraIntegral_le
    (a := 1 / 2) (by norm_num) hβ'
  let B := (1 + C) * A₁
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨1 + A₀ + 2 * B, by positivity, ?_⟩
  intro T hT hT₁ u F hu hFc hTrace M P _hM hP huSize hFSize t ht x
  obtain ⟨U, hUc, hU⟩ := exists_flatTraceContinuousPath hu.1.continuousOn
  obtain ⟨G, hGc, hG⟩ := exists_flatTraceContinuousPath hFc
  have hsub : Ioo 0 t ⊆ Ioc 0 T := fun _ hs => ⟨hs.1, hs.2.le.trans ht.2⟩
  have hGSize (s : ℝ) (hs : s ∈ Ioo 0 t) : ‖G s‖ ≤ P * s ^ (-β) :=
    (ContinuousMap.norm_le _ (mul_nonneg hP (Real.rpow_nonneg hs.1.le _))).mpr
      (fun y => by simpa only [congrFun (hG s (hsub hs)) y] using hFSize s (hsub hs) y)
  let f (s : ℝ) := flatHeatOperator (t - s) (G s)
  have hDelay : Continuous (fun s : ℝ => Real.toNNReal (t - s)) :=
    continuous_real_toNNReal.comp (continuous_const.sub continuous_id)
  have hfc : ContinuousOn f (Ioo 0 t) :=
    continuous_flatHeatEvolution_apply.comp_continuousOn
      (hDelay.continuousOn.prodMk (hGc.mono hsub))
  obtain ⟨hI, hValue⟩ := hValueIntegral (M := P) ht.1 hfc (fun s hs => by
    rw [neg_zero, Real.rpow_zero, mul_one]
    exact ((flatHeatOperator (E := E) (t - s)).le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (norm_flatHeatOperator_le_one (E := E) _)).trans
        (hGSize s hs)))
  have hEq (y : Torus2) : u t y = (∫ s in 0..t, f s) y := by
    let ev : C(Torus2, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ y
    change u t y = ev (∫ s in 0..t, f s)
    rw [← ev.intervalIntegral_comp_comm hI]
    refine flatTrace_eq_integral_of_restarts hT ht.1
      ⟨ev.integrable_comp hI.1, ev.integrable_comp hI.2⟩
      (tendsto_flatTrace_restart_of_weakZero ht.1 ha' hU hTrace huSize y) ?_
    intro r hr
    have hR := flatTrace_positive_restart hr.1 hr.2 ht.2 hu hUc hGc hU hG
    have hIr : IntervalIntegrable f volume r t := hI.mono_set (by
      rw [uIcc_of_le hr.2.le, uIcc_of_le ht.1.le]
      exact Icc_subset_Icc_left hr.1.le)
    have h := congrArg ev hR
    change U t y = flatHeatOperator (t - r) (U r) y + ev (∫ s in r..t, f s) at h
    rw [← ev.intervalIntegral_comp_comm hIr] at h
    simpa only [congrFun (hU t ht) y] using h
  constructor
  · let ev : C(Torus2, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ x
    rw [hEq x]
    change _ = ev (∫ s in 0..t, f s)
    rw [← ev.intervalIntegral_comp_comm hI]
    apply intervalIntegral.integral_congr_Ioo_of_le ht.1.le
    intro s hs
    have hd := sub_pos.mpr hs.2
    change _ = flatHeatEvolution (Real.toNNReal (t - s)) (G s) x
    rw [flatHeatEvolution_apply_pos_kernel_sub (by rwa [Real.coe_toNNReal _ hd.le]),
      Real.coe_toNNReal _ hd.le, hG s (hsub hs)]
  · let j (s : ℝ) := flatHeatSmoothing E (t - s) (G s)
    let J := ∫ s in 0..t, j s
    have hjc : ContinuousOn j (Ioo 0 t) :=
      ((continuousOn_flatHeatSmoothing E).comp (continuousOn_const.sub continuousOn_id)
        (show MapsTo (fun s : ℝ => t - s) (Ioo 0 t) (Ioi 0) from
          fun _ hs => sub_pos.mpr hs.2)).clm_apply (hGc.mono hsub)
    have hOpSize (r : ℝ) (hr : r ∈ Ioo 0 t) :
        ‖flatHeatSmoothing E r‖ ≤ (1 + C) * r ^ (-(1 / 2 : ℝ)) := by
      have hpow : 1 ≤ r ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_zero r]
        exact Real.rpow_le_rpow_of_exponent_ge hr.1 (hr.2.le.trans (ht.2.trans hT₁)) (by norm_num)
      refine (hSmooth r hr.1).trans ?_
      rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, add_mul, one_mul]
      exact add_le_add_left hpow _
    obtain ⟨hJ, hJet⟩ := hJetIntegral (M := (1 + C) * P) ht.1 hjc (fun s hs => by
      have hd : t - s ∈ Ioo 0 t := ⟨sub_pos.mpr hs.2, sub_lt_self _ hs.1⟩
      calc
        ‖j s‖ ≤ ‖flatHeatSmoothing E (t - s)‖ * ‖G s‖ :=
          (flatHeatSmoothing E (t - s)).le_opNorm _
        _ ≤ ((1 + C) * (t - s) ^ (-(1 / 2 : ℝ))) * (P * s ^ (-β)) :=
          mul_le_mul (hOpSize _ hd) (hGSize s hs) (norm_nonneg _)
            (mul_nonneg (by positivity) (Real.rpow_nonneg hd.1.le _))
        _ = _ := by ring)
    have hVal : (J.1.1 : Torus2 → E) = u t := by
      have hProject : torusC1ValueCLM J = ∫ s in 0..t, f s := by
        rw [show J = ∫ s in 0..t, j s from rfl,
          ← (torusC1ValueCLM (E := E)).intervalIntegral_comp_comm hJ]
        apply intervalIntegral.integral_congr_Ioo_of_le ht.1.le
        intro s hs
        change torusC1ValueCLM (j s) = f s
        rw [torusC1ValueCLM_apply]
        exact flatHeatSmoothing_value (sub_pos.mpr hs.2) (G s)
      rw [torusC1ValueCLM_apply] at hProject
      rw [hProject]
      exact funext fun y => (hEq y).symm
    have hv : ‖u t x‖ ≤ A₀ * P * t ^ (1 - β) := by
      rw [hEq x]
      exact ((∫ s in 0..t, f s).norm_coe_le_norm x).trans
        (hValue.trans_eq (by rw [sub_zero, mul_comm P A₀]))
    have hd (i : Fin 2) : ‖torusPartial i (u t) x‖ ≤ ‖J‖ := by
      rw [← hVal, torusPartial_eq_torusC1Submodule_snd]
      have hdir : ‖(Pi.single i 1 : Fin 2 → ℝ)‖ = 1 := by rw [Pi.norm_single, norm_one]
      calc
        _ ≤ ‖J.1.2 x‖ * ‖Pi.single i (1 : ℝ)‖ := (J.1.2 x).le_opNorm _
        _ = ‖J.1.2 x‖ := by rw [hdir, mul_one]
        _ ≤ ‖J.1.2‖ := J.1.2.norm_coe_le_norm x
        _ ≤ ‖J‖ := le_max_right _ _
    have hSum : (∑ i : Fin 2, ‖torusPartial i (u t) x‖) ≤ 2 * ‖J‖ := by
      rw [Fin.sum_univ_two, two_mul]
      exact add_le_add (hd 0) (hd 1)
    have hWeighted : Real.sqrt t * ‖J‖ ≤ B * P * t ^ (1 - β) := by
      refine (mul_le_mul_of_nonneg_left hJet (Real.sqrt_nonneg _)).trans_eq ?_
      rw [Real.sqrt_eq_rpow]
      dsimp only [B]
      rw [show (1 - β : ℝ) = 1 / 2 + (1 - 1 / 2 - β) by ring, Real.rpow_add ht.1]
      ring
    calc
      _ ≤ A₀ * P * t ^ (1 - β) + Real.sqrt t * (2 * ‖J‖) :=
        add_le_add hv (mul_le_mul_of_nonneg_left hSum (Real.sqrt_nonneg _))
      _ ≤ (A₀ + 2 * B) * P * t ^ (1 - β) := by
        rw [mul_left_comm (Real.sqrt t), add_mul, add_mul, mul_assoc (2 : ℝ), mul_assoc (2 : ℝ)]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hWeighted (by norm_num))
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only) hP) (Real.rpow_nonneg ht.1.le _)

end YangMillsGlobal.Proofs

end

