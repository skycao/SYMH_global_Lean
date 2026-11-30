/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.IsClassicalSolOn
public import YangMillsGlobal.Deterministic.System
public import YangMillsGlobal.Heat.CurvatureKernelWordEvolution
public import YangMillsGlobal.Heat.HigherCovariantCommutation
public import YangMillsGlobal.Heat.PositiveTimeEvolution
public import YangMillsGlobal.YMFlow.Gauge.ChartRestart
public import YangMillsGlobal.YMFlow.Defs

import YangMillsGlobal.YMFlow.Gauge.ChartSmoothBootstrap
import YangMillsGlobal.YMFlow.RoughBackgroundWeightedSecondJetTrace
import YangMillsGlobal.Heat.PositiveTimeKernel
import YangMillsGlobal.Heat.CurvaturePotentialWordLeibniz
import YangMillsGlobal.Heat.RoughCoefficientBounds
import YangMillsGlobal.Heat.TerminalForcedWordEstimates
import YangMillsGlobal.Deterministic.ConnectionCorrectionJets
import YangMillsGlobal.Deterministic.SystemNormTransfer
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.SYMHEps.CoefficientGrowth
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Positive slabs and terminal derivatives for short-time corrections

Internal regularity steps for the construction in §5 of `Yang-Mills_Global.tex` (L6921).
The zero-data flat Duhamel path restarts on every positive slab. A separate estimate
chooses a common short horizon for terminal derivative bounds on the half-windows.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal.Proofs

noncomputable local instance shortTimeRegularityDirectionSpace (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ ((Fin 2 → ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

noncomputable local instance shortTimeRegularityJetSpace (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (torusC1Submodule E) := instNormedSpaceTorusC1

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem shortTime_flatLap_map
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) {v : Torus2 → E} (hv : ContDiff ℝ 2 (v ∘ torusProj)) (x : Torus2) :
    flatLap (fun y => A (v y)) x = A (flatLap v x) := by
  have h₁ : ContDiff ℝ 1 (v ∘ torusProj) := hv.of_le (by simp)
  unfold flatLap
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := torusPartial_clm_comp A h₁ j
  rw [show torusPartial j (fun y => A (v y)) = fun y => A (torusPartial j v y) from funext h]
  have h₂ : ContDiff ℝ (1 + 1) (v ∘ torusProj) := by
    simpa only [one_add_one_eq_two] using hv
  have hP : ContDiff ℝ 1 (torusPartial j v ∘ torusProj) := by
    rw [show torusPartial j v ∘ torusProj =
      (ContinuousLinearMap.apply ℝ E (Pi.single j 1)) ∘ fderiv ℝ (v ∘ torusProj) from
        funext fun y => torusPartial_torusProj (h₁.differentiable (by simp) y) j]
    exact (ContinuousLinearMap.apply ℝ E (Pi.single j 1)).contDiff.comp
      (h₂.fderiv_right (m := 1) le_rfl)
  exact torusPartial_clm_comp A hP j x

omit [FiniteDimensional ℝ E] in
/-- Internal (L6921). Apply a continuous linear projection to a classical
inhomogeneous flat equation, allowing an alternative field on the positive slab. -/
theorem isClassicalSolOn_shortTime_map_flat
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) {T : ℝ} {u G : ℝ → Torus2 → E} {v K : ℝ → Torus2 → F}
    (hu : IsClassicalSolOn (fun t w x => flatLap w x + G t x) (Ioc 0 T) u)
    (hv : ∀ t ∈ Ioc 0 T, ∀ x, A (u t x) = v t x)
    (hK : ∀ t ∈ Ioc 0 T, ∀ x, A (G t x) = K t x) :
    IsClassicalSolOn (fun t w x => flatLap w x + K t x) (Ioc 0 T) v := by
  refine ⟨(A.contDiff.comp_contDiffOn hu.1).congr (fun q hq => (hv q.1 hq.1 _).symm), ?_⟩
  intro t ht x
  rw [interior_Ioc] at ht
  have ht' := Ioo_subset_Ioc_self ht
  have hd := (A.hasFDerivAt.comp_hasDerivAt t (hu.2 t (by rwa [interior_Ioc]) x))
  have hflat := shortTime_flatLap_map A (contDiff_torusLift_slice (hu.1.of_le (by simp)) ht') x
  rw [map_add, ← hflat, hK t ht' x, show (fun y => A (u t y)) = v t from funext (hv t ht')] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact (hv s (Ioo_subset_Ioc_self hs) x).symm

private theorem shortTime_pathDeriv_of_eval {a b : ℝ} {U W : ℝ → C(Torus2, E)}
    (hU : Continuous U) (hW : Continuous W)
    (hD : ∀ s ∈ Ioo a b, ∀ x : Torus2, HasDerivAt (fun q => U q x) (W s x) s)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt U (W t) t := by
  apply ((intervalIntegral.integral_hasDerivAt_right (hW.intervalIntegrable a t)
    hW.stronglyMeasurable.stronglyMeasurableAtFilter hW.continuousAt).const_add (U a))
      |>.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with q hq
  ext x
  let ev : C(Torus2, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ x
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hq.1.le
    (ev.continuous.comp hU).continuousOn
    (fun p (hp : p ∈ Ioo a q) => hD p ⟨hp.1, hp.2.trans hq.2⟩ x)
    ((ev.continuous.comp hW).intervalIntegrable a q)
  change (∫ p in a..q, ev (W p)) = _ at hI
  rw [ev.intervalIntegral_comp_comm (hW.intervalIntegrable a q)] at hI
  change U q x = U a x + ev (∫ p in a..q, W p)
  rw [hI]
  change U q x = U a x + (U q x - U a x)
  abel

/-- Internal (L6921). On a closed positive slab the value path of a classical
inhomogeneous flat equation equals its free evolution plus Duhamel forcing. -/
theorem shortTime_flatDuhamel_of_classical {a b : ℝ} (hab : a < b)
    {v : ℝ → Torus2 → E} (U F : C(Icc a b, C(Torus2, E)))
    (hU : ∀ s : Icc a b, (U s : Torus2 → E) = v s)
    (hv : ContDiffOn ℝ 2 (fun z : ℝ × (Fin 2 → ℝ) => v z.1 (torusProj z.2))
      (Icc a b ×ˢ univ))
    (hD : ∀ s : Ioo a b, ∀ x : Torus2,
      HasDerivAt (fun q => v q x)
        (flatLap (v s) x + F ⟨s, Ioo_subset_Icc_self s.2⟩ x) s) (t : Icc a b) :
    U t = flatHeatOperator ((t : ℝ) - a) (U ⟨a, le_rfl, hab.le⟩) +
      ∫ r in a..(t : ℝ), flatHeatOperator ((t : ℝ) - r) (IccExtend hab.le F r) := by
  let U' := IccExtend hab.le U
  let F' := IccExtend hab.le F
  have hU' : Continuous U' := U.continuous.Icc_extend'
  have hF' : Continuous F' := F.continuous.Icc_extend'
  have hLap : Continuous (fun z : Icc a b × Torus2 => flatLap (v z.1) z.2) := by
    apply continuous_torusLift_slab (f := fun s => flatLap (v s))
    unfold flatLap
    refine continuousOn_finsetSum _ fun j _ => ?_
    have h₁ := contDiffOn_torusPartial_lift (f := v) hab (m := 1)
      (by simpa only [one_add_one_eq_two] using hv) j
    exact (contDiffOn_torusPartial_lift (f := fun s => torusPartial j (v s))
      hab (m := 0) (by simpa using h₁) j).continuousOn
  let lap := (⟨_, hLap⟩ : C(Icc a b × Torus2, E)).curry
  let W := IccExtend hab.le lap + F'
  have hW : Continuous W := lap.continuous.Icc_extend'.add hF'
  have hval (s : ℝ) (hs : s ∈ Icc a b) : (U' s : Torus2 → E) = v s := by
    have he : U' s = U ⟨s, hs⟩ := IccExtend_of_mem hab.le U hs
    rw [he]
    exact hU ⟨s, hs⟩
  have hWval (s : ℝ) (hs : s ∈ Icc a b) (x : Torus2) :
      W s x = flatLap (v s) x + F ⟨s, hs⟩ x := by
    simp only [W, F', Pi.add_apply, ContinuousMap.add_apply, IccExtend_of_mem hab.le _ hs]
    rfl
  have hDeriv (s : ℝ) (hs : s ∈ Ioo a b) (x : Torus2) :
      HasDerivAt (fun q => U' q x) (W s x) s := by
    rw [hWval s (Ioo_subset_Icc_self hs)]
    apply (hD ⟨s, hs⟩ x).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with q hq
    exact congrFun (hval q (Ioo_subset_Icc_self hq)) x
  have hsub : Icc a (t : ℝ) ⊆ Icc a b := Icc_subset_Icc_right t.2.2
  have hi : Ioo a (t : ℝ) ⊆ Ioo a b := Ioo_subset_Ioo_right t.2.2
  have h := flatHeatEvolution_duhamel t.2.1 hU'.continuousOn hF'.continuousOn
    (v := W) (fun s hs => shortTime_pathDeriv_of_eval hU' hW hDeriv (hi hs))
    (fun s hs => by
      rw [hval s (hsub (Ioo_subset_Icc_self hs))]
      exact contDiff_torusLift_slice hv (hsub (Ioo_subset_Icc_self hs)))
    (fun s hs x => by
      have hst := hsub (Ioo_subset_Icc_self hs)
      rw [hWval s hst, hval s hst, show F' s = F ⟨s, hst⟩ from
        IccExtend_of_mem hab.le F hst]
      rfl)
  change U' t = flatHeatOperator ((t : ℝ) - a) (U' a) +
    ∫ r in a..(t : ℝ), flatHeatOperator ((t : ℝ) - r) (F' r) at h
  have htval : U' t = U t := IccExtend_val hab.le U t
  have haval : U' a = U ⟨a, le_rfl, hab.le⟩ := IccExtend_left hab.le U
  rwa [htval, haval] at h

/-- Internal (L6921). Continuous linear projections commute with the values of the
zero-data Duhamel jets. This lets the two separately weighted fixed-point components
be placed in one product space for positive-slab regularity. -/
theorem map_roughFlatJetDuhamel_shortTime_value
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {T b t : ℝ} (hT : 0 ≤ T) (hT₁ : T ≤ 1) (hb : b < 1) (ht : t ∈ Ioc 0 T)
    (L : E →L[ℝ] F) (f : C(Icc 0 T, C(Torus2, E))) (g : C(Icc 0 T, C(Torus2, F)))
    (hfg : ∀ s x, L (f s x) = g s x) (x : Torus2) :
    L ((roughFlatJetDuhamel hT b f t).1.1 x) = (roughFlatJetDuhamel hT b g t).1.1 x := by
  let evE := (ContinuousMap.evalCLM ℝ x).comp (torusC1ValueCLM (E := E))
  let evF := (ContinuousMap.evalCLM ℝ x).comp (torusC1ValueCLM (E := F))
  rw [← torusC1ValueCLM_apply (roughFlatJetDuhamel hT b f t),
    ← torusC1ValueCLM_apply (roughFlatJetDuhamel hT b g t)]
  change (L.comp evE) (∫ s in 0..t, flatHeatSmoothing E (t - s) (roughHeatUnweight hT b f s)) =
    evF (∫ s in 0..t, flatHeatSmoothing F (t - s) (roughHeatUnweight hT b g s))
  rw [← (L.comp evE).intervalIntegral_comp_comm
    (intervalIntegrable_roughFlatJetDuhamel hT hT₁ hb f ht)]
  rw [← evF.intervalIntegral_comp_comm (intervalIntegrable_roughFlatJetDuhamel hT hT₁ hb g ht)]
  apply intervalIntegral.integral_congr_Ioo_of_le ht.1.le
  intro s hs
  have hts := sub_pos.mpr hs.2
  simp only [ContinuousLinearMap.comp_apply, evE, evF, ContinuousMap.evalCLM_apply,
    torusC1ValueCLM_apply]
  change L ((flatHeatSmoothing E (t - s) (roughHeatUnweight hT b f s)).1.1 x) =
    (flatHeatSmoothing F (t - s) (roughHeatUnweight hT b g s)).1.1 x
  rw [flatHeatSmoothing_value hts, flatHeatSmoothing_value hts,
    flatHeatOperator_apply_pos hts, flatHeatOperator_apply_pos hts]
  have hc : Continuous (fun y => torusHeatKernel (t - s) y •
      roughHeatUnweight hT b f s (x - y)) :=
    (continuous_torusHeatKernel hts).smul
      ((roughHeatUnweight hT b f s).continuous.comp (continuous_const.sub continuous_id))
  have hI := hc.integrable_of_hasCompactSupport (μ := volume) (.of_compactSpace _)
  rw [← L.integral_comp_comm hI]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
  simp only [roughHeatUnweight, ContinuousMap.smul_apply,
    IccExtend_of_mem hT _ hsT, map_smul, hfg]

/-- Internal (L6921). A zero-data weighted Duhamel jet whose unweighted forcing agrees on
positive times with a smooth local function of the coefficients and first jet solves its
flat semilinear equation classically. Smoothness includes the closed right face. -/
theorem isClassicalSolOn_shortTime_of_roughFlatJetDuhamel {T b : ℝ}
    (hT : 0 < T) (hT₁ : T ≤ 1) (hb : b < 1)
    {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (Ψ : P × (E × ((Fin 2 → ℝ) →L[ℝ] E)) → E) (hΨ : ContDiff ℝ ∞ Ψ)
    (bg : ℝ → Torus2 → P)
    (hBg : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) => bg q.1 (torusProj q.2))
      (Ioc 0 T ×ˢ univ))
    (f : C(Icc 0 T, C(Torus2, E)))
    (hF : ∀ t ∈ Ioc 0 T, ∀ x,
      let J := roughFlatJetDuhamel hT.le b f t
      roughHeatUnweight hT.le b f t x = Ψ (bg t x, J.1.1 x, J.1.2 x)) :
    let J (t : ℝ) := roughFlatJetDuhamel hT.le b f t
    IsClassicalSolOn (fun t v x => flatLap v x + Ψ (bg t x, (J t).1.1 x, (J t).1.2 x))
      (Ioc 0 T) (fun t => (J t).1.1) := by
  intro J
  obtain ⟨_, _, hDuh⟩ := exists_roughFlatJetDuhamelCLM (E := E) 0 b le_rfl hb
  obtain ⟨Q, _, hQ⟩ := hDuh hT.le hT₁
  let A : C(Ioc 0 T, torusC1Submodule E) :=
    ⟨fun t => J t, continuous_roughMildFirstJet (Q f) (fun t => J t) (hQ f)⟩
  have hM : IsPositiveJetMild Ψ univ (fun t => bg t) A := by
    refine ⟨fun _ _ => mem_univ _, ?_⟩
    intro a ℓ ha hℓ _ haℓ
    obtain ⟨g, hg, hRestart⟩ :=
      exists_roughFlatJetDuhamel_restart_shift hT.le hT₁ hb f ha hℓ haℓ
    refine ⟨g, ?_, ?_⟩
    · intro s x
      rw [hg s]
      exact hF _ (positiveSlabShift ha haℓ s).2 x
    · intro s
      change J (a + (s : ℝ)) = flatHeatC1 (s : ℝ) (J (a + 0)) + _
      rw [add_zero]
      exact hRestart s
  refine ⟨hM.contDiffOn_infty_positiveSlab hT₁ isOpen_univ hΨ.contDiffOn hBg
    (v := fun t => (J t).1.1)
    (fun _ => rfl), ?_⟩
  obtain ⟨Bg, hJB⟩ := exists_torusFirstJetPath_of_contDiffOn_Ioc
    (hBg.of_le (show (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp))
  have hM' : IsPositiveJetMild Ψ univ (fun t x => (Bg t).1.1 x) A := by
    rw [show (fun t x => (Bg t).1.1 x) = (fun t : Ioc (0 : ℝ) T => bg t) from
      funext (fun t => funext (hJB t))]
    exact hM
  obtain ⟨W, hW⟩ := hM'.exists_firstJetPartials isOpen_univ
    ((hΨ.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).contDiffOn) Bg A
  intro t ht x
  rw [interior_Ioc] at ht
  let r := t / 2
  have hr : 0 < r := half_pos ht.1
  have hrt : r < t := half_lt_self ht.1
  have hrT : r ≤ T := hrt.le.trans ht.2.le
  have hLen : T - r ≤ 1 := by linarith
  let τ : Icc r T := ⟨t, hrt.le, ht.2.le⟩
  let tₚ : Ioc 0 T := ⟨t, ht.1, ht.2.le⟩
  obtain ⟨F, hFτ, hD⟩ := hM.exists_window_derivative W hW hr hrT le_rfl hLen
  have hEval := (ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivWithinAt t (hD τ)
  have hLap := flatLaplacianMap_eq_sum_of_firstJets (A tₚ) (fun j => W j tₚ)
    (fun j => hW j tₚ) (contDiff_two_of_torusFirstJet_partials _ _ (fun j => hW j tₚ))
  have hLap' : (∑ j, torusFirstJetPartialCLM j (W j tₚ)) x = flatLap (J t).1.1 x := by
    rw [← hLap]
    rfl
  change HasDerivWithinAt _ ((∑ j, torusFirstJetPartialCLM j (W j tₚ)) x + F τ x)
    (Icc r T) t at hEval
  rw [hLap', hFτ τ x] at hEval
  apply (hEval.hasDerivAt (mem_of_superset (Ioo_mem_nhds hrt ht.2) Ioo_subset_Icc_self))
    |>.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hrt ht.2] with s hs
  change (J s).1.1 x = (J (projIcc r T hrT s)).1.1 x
  rw [projIcc_of_mem hrT (Ioo_subset_Icc_self hs)]

/-- Internal (L6921). On the half-window ending at time `t`, a jet with bounded left
value and forcing bounded by `D * t ^ (α - 1/2) * ‖J‖ + A / t` has a uniform terminal
first-jet bound after multiplication by `t ^ (1/2)`. The estimate also applies to a
product jet, allowing a drift that couples the differentiated equations. -/
theorem exists_shortTime_terminalJet_le_of_halfWindow :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {T α A D R : ℝ}, 0 < T → T ≤ 1 → 0 < α →
      0 ≤ A → 0 ≤ D → 0 ≤ R →
      ∃ U ∈ Ioc 0 T, ∀ (t : ℝ) (ht : t ∈ Ioc 0 U),
        let hℓ : 0 ≤ t / 2 := div_nonneg ht.1.le zero_le_two
        let o : Icc 0 (t / 2) := ⟨0, le_rfl, hℓ⟩
        let e : Icc 0 (t / 2) := ⟨t / 2, hℓ, le_rfl⟩
        ∀ (J : C(Icc 0 (t / 2), torusC1Submodule E))
          (F : C(Icc 0 (t / 2), C(Torus2, E))),
          ‖(J o).1.1‖ ≤ R →
          (∀ s, ‖F s‖ ≤ D * t ^ (α - 1 / 2) * ‖J s‖ + A / t) →
          (∀ s : Icc 0 (t / 2),
            (J s).1.1 = flatHeatOperator s (J o).1.1 +
              ∫ r in 0..(s : ℝ), flatHeatOperator ((s : ℝ) - r) (IccExtend hℓ F r)) →
          t ^ (1 / 2 : ℝ) * ‖J e‖ ≤ K * (R + A) := by
  obtain ⟨C, hC, hGain⟩ := exists_norm_firstJet_terminal_le_of_value_restart (E := E)
  let k := (2 : ℝ) ^ (1 / 2 : ℝ)
  have hk : 0 ≤ k := by positivity
  refine ⟨k * (2 * C), mul_nonneg hk (mul_nonneg zero_le_two hC), ?_⟩
  intro T α A D R hT hT₁ hα hA hD hR
  have hLim : Tendsto (fun s : ℝ => (C * D) * s ^ α) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hα.ne', mul_zero] using
      (((Real.continuous_rpow_const hα.le).const_mul (C * D)).tendsto 0).mono_left
        nhdsWithin_le_nhds
  have hMem : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioc 0 T := Ioc_mem_nhdsGT hT
  obtain ⟨U, hU, hSmall⟩ := (hMem.and
    (hLim.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2))).exists
  refine ⟨U, hU, ?_⟩
  intro t ht hℓ o e J F hLeft hForce hEq
  have ht₁ : t ≤ 1 := ht.2.trans (hU.2.trans hT₁)
  have hHalf : 0 < t / 2 := half_pos ht.1
  have hPow : (t / 2) ^ (1 / 2 : ℝ) ≤ t ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hHalf.le (half_le_self ht.1.le) (by norm_num)
  have hDₜ : 0 ≤ D * t ^ (α - 1 / 2) := mul_nonneg hD (Real.rpow_nonneg ht.1.le _)
  have hSmallₜ : C * (t / 2) ^ (1 / 2 : ℝ) * (D * t ^ (α - 1 / 2)) ≤ 1 / 2 := by
    calc
      _ ≤ (C * t ^ (1 / 2 : ℝ)) * (D * t ^ (α - 1 / 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hC) hDₜ
      _ = (C * D) * t ^ α := by
        rw [mul_mul_mul_comm, ← Real.rpow_add ht.1, add_sub_cancel]
      _ ≤ (C * D) * U ^ α :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1.le ht.2 hα.le) (mul_nonneg hC hD)
      _ ≤ _ := hSmall.le
  have hFin := hGain hHalf ((half_le_self ht.1.le).trans ht₁) hDₜ
    (div_nonneg hA ht.1.le) hSmallₜ J F hForce hEq
  have hAₜ : (t / 2) * (A / t) ≤ A := by
    have hEqₜ : (t / 2) * (A / t) = A / 2 := by
      calc
        _ = A * (t / t) / 2 := by ring
        _ = _ := by rw [div_self ht.1.ne', mul_one]
    rw [hEqₜ]
    exact half_le_self hA
  calc
    _ = k * ((t / 2) ^ (1 / 2 : ℝ) * ‖J e‖) := by
      dsimp only [k]
      rw [Real.div_rpow ht.1.le (by norm_num)]
      field_simp
    _ ≤ k * (2 * C * (‖(J o).1.1‖ + (t / 2) * (A / t))) :=
      mul_le_mul_of_nonneg_left hFin hk
    _ ≤ k * (2 * C * (R + A)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add hLeft hAₜ) (mul_nonneg zero_le_two hC)) hk
    _ = _ := by ring

omit [FiniteDimensional ℝ E] in
private theorem shortTime_closedJetPath {a b : ℝ} (hab : a < b) {v : ℝ → Torus2 → E}
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => v z.1 (torusProj z.2))
      (Icc a b ×ˢ univ)) :
    ∃ J : C(Icc a b, torusC1Submodule E), ∀ s : Icc a b, (J s).1.1 = v s := by
  let J (s : Icc a b) := torusFirstJet (v s) ((contDiff_torusLift_slice hv s.2).of_le (by simp))
  refine ⟨⟨J, ?_⟩, fun _ => rfl⟩
  apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
  refine (ContinuousMap.continuous_of_continuous_uncurry (fun s => (J s).1.1) ?_).prodMk
    (ContinuousMap.continuous_of_continuous_uncurry (fun s => (J s).1.2) ?_)
  · exact continuous_torusLift_slab hv.continuousOn
  · change Continuous (fun q : Icc a b × Torus2 => torusSpatialDerivative (v q.1) q.2)
    unfold torusSpatialDerivative
    refine continuous_finsetSum _ fun j _ => ?_
    exact ((ContinuousLinearMap.smulRightL ℝ (Fin 2 → ℝ) E) _).continuous.comp
      (continuous_torusLift_slab (f := fun s => torusPartial j (v s))
        (contDiffOn_torusPartial_lift (f := v) hab (m := 0) (hv.of_le (by simp)) j).continuousOn)

/-- Internal (L6921). Shift the closed window ending at a positive time to
`[0,t/2]`, preserving the graph of the spatial derivative and the Duhamel equation. -/
theorem shortTime_halfWindow_restart {t : ℝ} (ht : 0 < t)
    {v F : ℝ → Torus2 → E}
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => v z.1 (torusProj z.2))
      (Icc (t / 2) t ×ˢ univ))
    (hF : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => F z.1 (torusProj z.2))
      (Icc (t / 2) t ×ˢ univ))
    (hD : ∀ s ∈ Ioo (t / 2) t, ∀ x,
      HasDerivAt (fun r => v r x) (flatLap (v s) x + F s x) s) :
    let hℓ := (half_pos ht).le
    let o : Icc 0 (t / 2) := ⟨0, le_rfl, hℓ⟩
    ∃ (J : C(Icc 0 (t / 2), torusC1Submodule E)) (G : C(Icc 0 (t / 2), C(Torus2, E))),
      (∀ s : Icc 0 (t / 2), (J s).1.1 = v (t / 2 + s)) ∧
      (∀ (s : Icc 0 (t / 2)) x, G s x = F (t / 2 + s) x) ∧
      ∀ s : Icc 0 (t / 2), (J s).1.1 = flatHeatOperator s (J o).1.1 +
        ∫ r in 0..(s : ℝ), flatHeatOperator ((s : ℝ) - r) (IccExtend hℓ G r) := by
  intro hℓ o
  let a := t / 2
  let w (s : ℝ) := v (a + s)
  let H (s : ℝ) := F (a + s)
  let i (q : ℝ × (Fin 2 → ℝ)) := (a + q.1, q.2)
  have hi : ContDiff ℝ (⊤ : ℕ∞) i := (contDiff_const.add contDiff_fst).prodMk contDiff_snd
  have hmap : MapsTo i (Icc 0 a ×ˢ univ) (Icc a t ×ˢ univ) := by
    intro q hq
    have hq' : 0 ≤ q.1 ∧ q.1 ≤ a := hq.1
    exact ⟨⟨le_add_of_nonneg_right hq'.1, by
      change a + q.1 ≤ t
      dsimp only [a] at *
      linarith [hq'.2]⟩, mem_univ _⟩
  have hw : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => w z.1 (torusProj z.2))
      (Icc 0 a ×ˢ univ) := hv.comp hi.contDiffOn hmap
  have hH : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => H z.1 (torusProj z.2))
      (Icc 0 a ×ˢ univ) := hF.comp hi.continuous.continuousOn hmap
  obtain ⟨J, hJ⟩ := shortTime_closedJetPath (half_pos ht) hw
  let G := (⟨fun q : Icc 0 a × Torus2 => H q.1 q.2,
    continuous_torusLift_slab hH⟩ : C(Icc 0 a × Torus2, E)).curry
  let W : C(Icc 0 a, C(Torus2, E)) := ⟨fun r => (J r).1.1,
    (continuous_fst.comp continuous_subtype_val).comp J.continuous⟩
  refine ⟨J, G, hJ, fun _ _ => rfl, ?_⟩
  have hDw (s : Ioo 0 a) (x : Torus2) :
      HasDerivAt (fun r => w r x) (flatLap (w s) x + G ⟨s, Ioo_subset_Icc_self s.2⟩ x) s := by
    have hs : a + s ∈ Ioo a t := ⟨lt_add_of_pos_right _ s.2.1, by
      have h := s.2.2
      dsimp only [a] at *
      linarith⟩
    change HasDerivAt (fun r => v (a + r) x) (flatLap (v (a + s)) x + F (a + s) x) s
    simpa only [one_smul, Function.comp_def] using
      (hD (a + s) hs x).scomp (s : ℝ) ((hasDerivAt_id (s : ℝ)).const_add a)
  intro s
  simpa only [sub_zero, W, o, a, ContinuousMap.coe_mk] using shortTime_flatDuhamel_of_classical
    (half_pos ht) W G hJ (hw.of_le (by simp)) hDw s

/-- Internal (L6921). On a half-window write `P` for the inverse Higgs value
scale, `Q` for the inverse parabolic length, and `J` for the flat derivative of
the normalized gradient. The differentiated force polynomials have a common
bound after dividing by the gradient scales `Q` and `P * Q`. -/
theorem shortTime_forcePolynomials_first_le {M P Q J : ℝ}
    (hM : 1 ≤ M) (hP : 1 ≤ P) (hPQ : P ^ 2 ≤ Q) (hJ : 0 ≤ J)
    {b h : Fin 3 → ℝ} (hb : ∀ i, 0 ≤ b i) (hh : ∀ i, 0 ≤ h i)
    (hb₀ : b 0 ≤ M) (hb₁ : b 1 ≤ M * Q) (hb₂ : b 2 ≤ M * Q * (J + Q))
    (hh₀ : h 0 ≤ M * P) (hh₁ : h 1 ≤ M * P * Q) (hh₂ : h 2 ≤ M * P * Q * (J + Q)) :
    let A := P ^ 2 * J + Q ^ 2
    b 1 ^ 2 + b 0 * b 2 + b 0 ^ 2 * b 1 + h 1 ^ 2 + h 0 * h 2 +
        b 1 * h 0 ^ 2 + b 0 * h 0 * h 1 ≤ 7 * M ^ 3 * Q * A ∧
      b 1 * h 1 + b 0 * h 2 + b 0 * b 1 * h 0 + b 0 ^ 2 * h 1 + h 0 ^ 2 * h 1 ≤
        5 * M ^ 3 * (P * Q) * A := by
  intro A
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hP₀ : 0 ≤ P := zero_le_one.trans hP
  have hP₂ : 1 ≤ P ^ 2 := one_le_pow₀ hP
  have hQ := hP₂.trans hPQ
  have hQ₀ : 0 ≤ Q := zero_le_one.trans hQ
  have hJQ : 0 ≤ J + Q := add_nonneg hJ hQ₀
  have hQ₂ : Q ≤ Q ^ 2 := by nlinarith [mul_nonneg hQ₀ (sub_nonneg.mpr hQ)]
  have hA : P ^ 2 * (J + Q) ≤ A := by
    dsimp only [A]
    nlinarith [mul_le_mul_of_nonneg_right hPQ hQ₀]
  have hQA : Q ≤ A := hQ₂.trans (le_add_of_nonneg_left (mul_nonneg (sq_nonneg P) hJ))
  have hJQA : J + Q ≤ A :=
    (le_mul_of_one_le_left hJQ hP₂).trans hA
  have hPQA : P ^ 2 * Q ≤ A :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hJ) (sq_nonneg P)).trans hA
  have hP₂A : P ^ 2 ≤ A := hPQ.trans hQA
  have h₁A : 1 ≤ A := hQ.trans hQA
  have hM₂ : M ^ 2 ≤ M ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg M) (sub_nonneg.mpr hM)]
  constructor
  · calc
      _ ≤ (M * Q) ^ 2 + M * (M * Q * (J + Q)) + M ^ 2 * (M * Q) +
          (M * P * Q) ^ 2 + (M * P) * (M * P * Q * (J + Q)) +
          (M * Q) * (M * P) ^ 2 + M * (M * P) * (M * P * Q) := by
            gcongr <;> first | exact hb _ | exact hh _
      _ = M ^ 2 * Q * (Q + (J + Q) + P ^ 2 * Q + P ^ 2 * (J + Q)) +
          M ^ 3 * Q * (1 + P ^ 2 + P ^ 2) := by ring
      _ ≤ M ^ 3 * Q * (A + A + A + A) + M ^ 3 * Q * (A + A + A) := by
            gcongr
      _ = _ := by ring
  · calc
      _ ≤ (M * Q) * (M * P * Q) + M * (M * P * Q * (J + Q)) +
          M * (M * Q) * (M * P) + M ^ 2 * (M * P * Q) +
          (M * P) ^ 2 * (M * P * Q) := by
            gcongr <;> first | exact hb _ | exact hh _
      _ = M ^ 2 * (P * Q) * (Q + (J + Q)) + M ^ 3 * (P * Q) * (1 + 1 + P ^ 2) := by ring
      _ ≤ M ^ 3 * (P * Q) * (A + A) + M ^ 3 * (P * Q) * (A + A + A) := by
            gcongr
      _ = _ := by ring

omit [FiniteDimensional ℝ E] in
private theorem shortTime_jet_pointwise_le (J : torusC1Submodule E) (x : Torus2) :
    ‖J.1.1 x‖ ≤ ‖J‖ ∧ ∀ j : Fin 2, ‖torusPartial j J.1.1 x‖ ≤ ‖J‖ := by
  refine ⟨(J.1.1.norm_coe_le_norm x).trans (le_max_left _ _), fun j => ?_⟩
  rw [torusPartial_eq_torusC1Submodule_snd]
  have h := (J.1.2 x).le_opNorm (Pi.single j (1 : ℝ))
  rw [Pi.norm_single, norm_one, mul_one] at h
  exact h.trans ((J.1.2.norm_coe_le_norm x).trans (le_max_right _ _))

/-- Internal (L6921). Pointwise terminal estimate for a family of normalized
classical flat equations, with an arbitrarily coupled forcing bounded by the
value and coordinate derivatives on its own half-window. -/
theorem exists_shortTime_terminalPartials_le_of_flat
    {T α A D R : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1) (hα : 0 < α)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (v F : ℝ → ℝ → Torus2 → E)
    (hv : ∀ t ∈ Ioc 0 T,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => v t z.1 (torusProj z.2))
        (Icc (t / 2) t ×ˢ univ))
    (hF : ∀ t ∈ Ioc 0 T,
      ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => F t z.1 (torusProj z.2))
        (Icc (t / 2) t ×ˢ univ))
    (hEq : ∀ t ∈ Ioc 0 T, ∀ s ∈ Ioo (t / 2) t, ∀ x,
      HasDerivAt (fun r => v t r x) (flatLap (v t s) x + F t s x) s)
    (hLeft : ∀ t ∈ Ioc 0 T, ∀ x, ‖v t (t / 2) x‖ ≤ R)
    (hForce : ∀ t ∈ Ioc 0 T, ∀ s ∈ Icc (t / 2) t, ∀ x,
      ‖F t s x‖ ≤ D * t ^ (α - 1 / 2) *
        max ‖v t s x‖ (⨆ i : Fin 2, ‖torusPartial i (v t s) x‖) + A / t) :
    ∃ W ∈ Ioc 0 T, ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Ioc 0 W, ∀ x, ∀ j : Fin 2,
      t ^ (1 / 2 : ℝ) * ‖torusPartial j (v t t) x‖ ≤ K := by
  obtain ⟨K, hK, hGain⟩ := exists_shortTime_terminalJet_le_of_halfWindow (E := E)
  obtain ⟨W, hW, hGain⟩ := hGain hT hT₁ hα hA hD hR
  refine ⟨W, hW, K * (R + A), mul_nonneg hK (add_nonneg hR hA), ?_⟩
  intro t ht x j
  have htT : t ∈ Ioc 0 T := ⟨ht.1, ht.2.trans hW.2⟩
  obtain ⟨J, G, hJ, hG, hJG⟩ := shortTime_halfWindow_restart ht.1 (hv t htT) (hF t htT)
    (hEq t htT)
  have hl := (half_pos ht.1).le
  let o : Icc 0 (t / 2) := ⟨0, le_rfl, hl⟩
  let e : Icc 0 (t / 2) := ⟨t / 2, hl, le_rfl⟩
  have hJo : ‖(J o).1.1‖ ≤ R := by
    apply (ContinuousMap.norm_le _ hR).mpr
    intro y
    rw [hJ o]
    simpa only [o, add_zero] using hLeft t htT y
  have hGJ (s : Icc 0 (t / 2)) : ‖G s‖ ≤ D * t ^ (α - 1 / 2) * ‖J s‖ + A / t := by
    have hcoef := mul_nonneg hD (Real.rpow_nonneg ht.1.le (α - 1 / 2))
    apply (ContinuousMap.norm_le _ (add_nonneg (mul_nonneg hcoef (norm_nonneg _))
      (div_nonneg hA ht.1.le))).mpr
    intro y
    have hs : t / 2 + (s : ℝ) ∈ Icc (t / 2) t := ⟨le_add_of_nonneg_right s.2.1, by
      linarith [s.2.2]⟩
    have hp := shortTime_jet_pointwise_le (J s) y
    rw [hJ s] at hp
    rw [hG s y]
    exact (hForce t htT _ hs y).trans (add_le_add
      (mul_le_mul_of_nonneg_left (max_le hp.1 (ciSup_le hp.2)) hcoef) le_rfl)
  have htJet := hGain t ht J G hJo hGJ hJG
  have hterm : (J e).1.1 = v t t := by
    rw [hJ e]
    exact congrArg (v t) (show t / 2 + t / 2 = t by ring)
  exact (mul_le_mul_of_nonneg_left (by rw [← hterm]; exact
    (shortTime_jet_pointwise_le (J e) x).2 j) (Real.rpow_nonneg ht.1.le _)).trans htJet

private theorem shortTime_covSecond_le_of_normalized {𝔤 V : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (act : 𝔤 →L[ℝ] V →L[ℝ] V) {t a : ℝ} (ht : 0 < t)
    (B : Torus2 → OneFormVal 𝔤) (v : Torus2 → V) (x : Torus2) (i j : Fin 2)
    (hv : ContDiff ℝ 1
      (covD ((ContinuousLinearMap.coeLM ℝ).comp act.toLinearMap) B j v ∘ torusProj))
    {K L M : ℝ}
    (hPartial : t ^ (1 / 2 : ℝ) * ‖torusPartial i
      (fun y => t ^ ((1 + a) / 2) •
        covD ((ContinuousLinearMap.coeLM ℝ).comp act.toLinearMap) B j v y) x‖ ≤ K)
    (hAct : t ^ (1 / 2 : ℝ) * ‖act (B x i)‖ ≤ L)
    (hFirst : t ^ ((1 + a) / 2) *
      ‖covD ((ContinuousLinearMap.coeLM ℝ).comp act.toLinearMap) B j v x‖ ≤ M) :
    t ^ ((2 + a) / 2) * ‖covariantDerivativeWord
      ((ContinuousLinearMap.coeLM ℝ).comp act.toLinearMap) B v [i, j] x‖ ≤ K + L * M := by
  let w := covD ((ContinuousLinearMap.coeLM ℝ).comp act.toLinearMap) B j v
  let q := t ^ ((1 + a) / 2)
  let p := t ^ (1 / 2 : ℝ)
  have hq : 0 ≤ q := Real.rpow_nonneg ht.le _
  have hp : 0 ≤ p := Real.rpow_nonneg ht.le _
  have heq : torusPartial i (fun y => q • w y) x = q • torusPartial i w x :=
    torusPartial_clm_comp (q • ContinuousLinearMap.id ℝ V) hv i x
  change p * ‖torusPartial i (fun y => q • w y) x‖ ≤ K at hPartial
  rw [heq, norm_smul, Real.norm_of_nonneg hq] at hPartial
  have hpow : t ^ ((2 + a) / 2) = p * q := by
    dsimp only [p, q]
    rw [← Real.rpow_add ht]
    ring_nf
  change t ^ ((2 + a) / 2) * ‖torusPartial i w x + act (B x i) (w x)‖ ≤ _
  rw [hpow]
  calc
    _ ≤ (p * q) * (‖torusPartial i w x‖ + ‖act (B x i)‖ * ‖w x‖) :=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add le_rfl ((act (B x i)).le_opNorm _))) (mul_nonneg hp hq)
    _ = p * (q * ‖torusPartial i w x‖) + (p * ‖act (B x i)‖) * (q * ‖w x‖) := by ring
    _ ≤ K + L * M := add_le_add hPartial
      (mul_le_mul hAct hFirst (mul_nonneg hq (norm_nonneg _))
        ((mul_nonneg hp (norm_nonneg _)).trans hAct))

/-- Internal (L6921). Pass from terminal flat partials of the normalized
covariant gradient to finiteness of the deterministic continuity norm. -/
theorem shortTime_finiteJets_of_terminalCovGradient {𝔤 V : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (act : 𝔤 →L[ℝ] V →L[ℝ] V) {T a : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {v : ℝ → Torus2 → V}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => v z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    {K L M : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hVal : ∀ t ∈ Ioc 0 T, ∀ x, t ^ (a / 2) * ‖v t x‖ ≤ M)
    (hAct : ∀ t ∈ Ioc 0 T, ∀ x i, t ^ (1 / 2 : ℝ) * ‖act (B t x i)‖ ≤ L)
    (hFirst : ∀ t ∈ Ioc 0 T, ∀ x j, t ^ ((1 + a) / 2) *
      ‖covD ((ContinuousLinearMap.coeLM ℝ).comp act.toLinearMap) (B t) j (v t) x‖ ≤ M)
    (hPartial : ∀ t ∈ Ioc 0 T, ∀ x i j, t ^ (1 / 2 : ℝ) * ‖torusPartial i
      (fun y => t ^ ((1 + a) / 2) •
        covD ((ContinuousLinearMap.coeLM ℝ).comp act.toLinearMap) (B t) j (v t) y) x‖ ≤ K) :
    deterministicContinuityNorm ((ContinuousLinearMap.coeLM ℝ).comp act.toLinearMap) B T a v <
      ⊤ := by
  let ρ := (ContinuousLinearMap.coeLM ℝ).comp act.toLinearMap
  let A := M + K + L * M
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hMA : M ≤ A := by dsimp only [A]; linarith [mul_nonneg hL hM]
  have hKLA : K + L * M ≤ A := by dsimp only [A]; linarith
  have hJet (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) (j : Fin 3) :
      t ^ ((((j : ℕ) : ℝ) + a) / 2) * deterministicForceJetSize ρ (B t) (v t) x j ≤ 4 * A := by
    let p := t ^ ((((j : ℕ) : ℝ) + a) / 2)
    have hWord (w : List (Fin 2)) (hw : w ∈ covariantDerivativeWords j) :
        p * ‖covariantDerivativeWord ρ (B t) (v t) w x‖ ≤ A := by
      have hlen := mem_covariantDerivativeWords_iff.mp hw
      fin_cases j
      · have he : w = [] := List.length_eq_zero_iff.mp hlen
        subst w
        simpa [p, covariantDerivativeWord] using (hVal t ht x).trans hMA
      · obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp hlen
        simpa [p, covariantDerivativeWord] using (hFirst t ht x i).trans hMA
      · obtain ⟨i, j, rfl⟩ := List.length_eq_two.mp hlen
        have hsub : Icc (t / 2) t ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
          prod_mono (fun _ hs => ⟨(half_pos ht.1).trans_le hs.1, hs.2.trans ht.2⟩) Subset.rfl
        have hs := contDiffOn_covD_torusLift ρ (half_lt_self ht.1)
          (hB.mono hsub) (hv.mono hsub) j
        have hgrad := contDiff_torusLift_slice (f := fun s => covD ρ (B s) j (v s))
          (hs.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞)))
          (show t ∈ Icc (t / 2) t from ⟨half_le_self ht.1.le, le_rfl⟩)
        simpa [p] using (shortTime_covSecond_le_of_normalized act ht.1 (B t) (v t) x i j hgrad
          (hPartial t ht x i j) (hAct t ht x i) (hFirst t ht x j)).trans hKLA
    change p * _ ≤ _
    unfold deterministicForceJetSize
    rw [← List.sum_map_mul_left]
    calc
      _ ≤ (covariantDerivativeWords j).length • A := by
        rw [← List.length_map (f := fun w => p * ‖covariantDerivativeWord ρ (B t) (v t) w x‖)]
        refine List.sum_le_length_nsmul _ _ (fun _ hy => ?_)
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
        exact hWord w hw
      _ ≤ 4 * A := by
        rw [nsmul_eq_mul, forcedWord_count_internal]
        exact mul_le_mul_of_nonneg_right (by fin_cases j <;> norm_num) hA
  have hnorm := (deterministicContinuityNorm_compare_pointwise_jets ρ (a := a) hT hB hv).2
  apply hnorm.trans_lt
  calc
    _ ≤ 4 * ENNReal.ofReal (4 * A) := by
      gcongr
      exact iSup_le fun j => iSup_le fun t => iSup_le fun ht => iSup_le fun x =>
        ENNReal.ofReal_le_ofReal (hJet t ht x j)
    _ < ⊤ := ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top

section CommutedEquation
variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (L6921). For a constant normalization `q`, commute one background
derivative through a forced scalar heat equation and put its Laplacian in flat
form. The first-order coefficients now multiply flat partials of the
normalized component itself. -/
theorem isClassicalSolOn_shortTime_normalizedCovD_flat
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →L[ℝ] W →L[ℝ] W)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u G : ℝ → Torus2 → W}
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => G z.1 (torusProj z.2))
      (Icc a b ×ˢ univ))
    (hu : IsClassicalSolOn (fun r v x =>
      covLap ((ContinuousLinearMap.coeLM ℝ).comp act.toLinearMap) (B r) v x + G r x)
      (Icc a b) u) (q : ℝ) (j : Fin 2) :
    let ρ := (ContinuousLinearMap.coeLM ℝ).comp act.toLinearMap
    let w (s : ℝ) (x : Torus2) := q • covD ρ (B s) j (u s) x
    let F (s : ℝ) (x : Torus2) :=
      (∑ i, covLapFirstOrder act (B s) i x (torusPartial i (w s) x)) +
        covLapZerothOrder act (B s) x (w s x) + q • covD ρ (B s) j (G s) x +
        curvatureContraction ρ (fun i => curvature S (B s) x j i)
          (fun i => q • covD ρ (B s) i (u s) x)
    IsClassicalSolOn (fun s v x => flatLap v x + F s x) (Icc a b) w ∧
      ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => F z.1 (torusProj z.2)) (Icc a b ×ˢ univ) := by
  intro ρ w F
  have hsub : Icc a b ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
    prod_mono (fun _ hr => ⟨ha.trans_le hr.1, hr.2.trans hb⟩) Subset.rfl
  have hBs := hB.1.mono hsub
  have hw (i : Fin 2) := (contDiffOn_covD_torusLift ρ hab hBs hu.1 i).const_smul q
  have hCurv (i : Fin 2) := contDiffOn_curvature_torusLift S hab (m := (⊤ : ℕ∞)) hBs j i
  have hD : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => w z.1 (torusProj z.2))
      (Icc a b ×ˢ univ) := hw j
  refine ⟨⟨hD, ?_⟩, ?_⟩
  · intro s hs x
    rw [interior_Icc] at hs
    have hs' := Ioo_subset_Icc_self hs
    have hdu (y : Torus2) := hu.2 s (by rwa [interior_Icc]) y
    have hu' := contDiff_torusLift_slice (hu.1.of_le (by simp : (3 : ℕ∞ω) ≤ (⊤ : ℕ∞))) hs'
    have hG' := contDiff_torusLift_slice (hG.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))) hs'
    have hd := hasDerivAt_covD_forced_heat_of_isYMFlowOn S ρ hact ha hb hs hB
      (hu.1.of_le (by simp)) hu' (hG'.differentiable one_ne_zero) hdu j x
    have hAv := contDiff_torusLift_slice (hBs.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))) hs'
    have hV := contDiff_torusLift_slice (f := fun r => covD ρ (B r) j (u r))
      ((contDiffOn_covD_torusLift ρ hab hBs hu.1 j).of_le
        (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))) hs'
    have hL := covLap_eq_sum_torusPartial_add act hAv hV x
    have hScale (i : Fin 2) : torusPartial i (w s) x =
        q • torusPartial i (covD ρ (B s) j (u s)) x :=
      torusPartial_clm_comp (q • ContinuousLinearMap.id ℝ W) (hV.of_le (by simp)) i x
    have hLap := shortTime_flatLap_map (q • ContinuousLinearMap.id ℝ W) hV x
    change flatLap (w s) x = q • flatLap (covD ρ (B s) j (u s)) x at hLap
    have hCurvScale :
        curvatureContraction ρ (fun i => curvature S (B s) x j i)
            (fun i => q • covD ρ (B s) i (u s) x) =
          q • curvatureContraction ρ (fun i => curvature S (B s) x j i)
            (fun i => covD ρ (B s) i (u s) x) := by
      simp only [curvatureContraction, map_smul, ← Finset.smul_sum, smul_comm q (2 : ℝ)]
    have hRhs : flatLap (w s) x + F s x = q •
        (covLap ρ (B s) (covD ρ (B s) j (u s)) x + covD ρ (B s) j (G s) x +
          curvatureContraction ρ (fun i => curvature S (B s) x j i)
            (fun i => covD ρ (B s) i (u s) x)) := by
      rw [show covLap ρ (B s) (covD ρ (B s) j (u s)) x = _ from hL]
      unfold F
      rw [hLap, hCurvScale]
      simp only [Finset.sum_add_distrib, smul_add, flatLap, Finset.smul_sum, hScale,
        map_smul, w]
      abel
    change HasDerivAt (fun r => w r x) (flatLap (w s) x + F s x) s
    rw [hRhs]
    exact hd.const_smul q
  · have h₁ (i : Fin 2) := contDiffOn_covLapFirstOrder_lift act hBs i
    have h₂ := contDiffOn_covLapZerothOrder_lift act hab (m := (⊤ : ℕ∞)) hBs
    have hP (i : Fin 2) := contDiffOn_torusPartial_lift (f := w) hab (m := 0)
      (hD.of_le (by simp)) i
    have hSum := continuousOn_finsetSum (s := Finset.univ) (fun i _ =>
      (h₁ i).continuousOn.clm_apply (hP i).continuousOn)
    have hGd := ((contDiffOn_covD_torusLift ρ hab hBs hG j).const_smul q).continuousOn
    have hR := (continuousOn_finsetSum (s := Finset.univ) (fun i _ =>
      ((act.contDiff.comp_contDiffOn (hCurv i)).clm_apply (hw i)).continuousOn)).const_smul
        (2 : ℝ)
    exact (((hSum.add (h₂.continuousOn.clm_apply hD.continuousOn)).add hGd).add hR)

/-- Internal (L6921). Put the two system equations into covariant Laplacian
form on a positive closed slab, with smooth forcing up to both endpoints. -/
theorem shortTime_covariantSystem_slab (S : YMHSetting n 𝔤 V) {a b T : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B C : ℝ → Torus2 → OneFormVal 𝔤} {H : ℝ → Torus2 → V} {H₀ : TestDual V}
    (hB : IsYMFlowOn S (Ioc 0 T) B) (hSol : IsDeterministicSystemSol S T B C H H₀) :
    let P (s : ℝ) (x : Torus2) := curvatureHeatPotential S S.bracket (B s) x (C s x)
    let G (s : ℝ) (x : Torus2) := deterministicConnectionForce S (B s) (C s) (H s) x + P s x
    let F (s : ℝ) := deterministicHiggsForce S (B s) (C s) (H s)
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => G z.1 (torusProj z.2))
        (Icc a b ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => F z.1 (torusProj z.2))
        (Icc a b ×ˢ univ) ∧
      IsClassicalSolOn (fun s v x => covLap (oneFormAct S.bracket) (B s) v x + G s x) (Icc a b) C ∧
      IsClassicalSolOn (fun s v x => covLap (higgsAct S) (B s) v x + F s x) (Icc a b) H := by
  intro P G F
  have hSys := (isDeterministicSystemSol_iff_isExpanded S hB).mp hSol
  have hsub : Icc a b ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
    prod_mono (fun _ hr => ⟨ha.trans_le hr.1, hr.2.trans hb⟩) Subset.rfl
  have hBs := hB.1.mono hsub
  have hCs := hSys.2.1.1.mono hsub
  have hHs := hSys.2.2.1.1.mono hsub
  have hCj (j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => C z.1 (torusProj z.2) j) (Icc a b ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp_contDiffOn hCs
  have hD (j i : Fin 2) := contDiffOn_covD_torusLift S.bracket hab
    (m := (⊤ : ℕ∞)) (u := fun t x => C t x i) hBs (hCj i) j
  have hbr {f g : ℝ × (Fin 2 → ℝ) → 𝔤}
      (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Icc a b ×ˢ univ))
      (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Icc a b ×ˢ univ)) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S.bracket (f z) (g z)) (Icc a b ×ˢ univ) :=
    (S.bracket.toContinuousBilinearMap.contDiff.comp_contDiffOn hf).clm_apply hg
  have hSelf : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      backgroundDeturckForce S (B z.1) (C z.1) (torusProj z.2)) (Icc a b ×ˢ univ) := by
    apply contDiffOn_piLp'
    intro i
    exact ContDiffOn.sum (s := Finset.univ) fun j _ =>
      (((hbr (hCj j) (hD j i)).const_smul (2 : ℝ)).sub (hbr (hCj j) (hD i j))).add
        (hbr (hCj j) (hbr (hCj j) (hCj i)))
  have hCurrent : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      deterministicHiggsCurrent S (B z.1 + C z.1) (H z.1) (torusProj z.2)) (Icc a b ×ˢ univ) := by
    apply contDiffOn_piLp'
    intro i
    have hDH := contDiffOn_covD_torusLift (higgsAct S) hab (m := (⊤ : ℕ∞))
      (B := B + C) (hBs.add hCs) (u := H) hHs i
    let current := ((TensorProduct.mk ℝ V V).compr₂ (bil S)).toContinuousBilinearMap
    exact (current.contDiff.comp_contDiffOn hHs).clm_apply hDH
  have hCurv : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      curvature S (B z.1) (torusProj z.2)) (Icc a b ×ˢ univ) :=
    contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j =>
      contDiffOn_curvature_torusLift S hab (m := (⊤ : ℕ∞)) hBs i j
  have hPot : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => P z.1 (torusProj z.2))
      (Icc a b ×ˢ univ) := by
    have h := ((curvatureHeatAction S.bracket).contDiff.comp_contDiffOn hCurv).clm_apply hCs
    exact h.const_smul (2 : ℝ)
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => F z.1 (torusProj z.2))
      (Icc a b ×ˢ univ) := by
    have hρ (j : Fin 2) := S.ρStar.toContinuousLinearMap.contDiff.comp_contDiffOn (hCj j)
    have hDH (j : Fin 2) := contDiffOn_covD_torusLift (higgsAct S) hab (m := (⊤ : ℕ∞)) hBs hHs j
    have hCube : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
        ‖H z.1 (torusProj z.2)‖ ^ 2 • H z.1 (torusProj z.2)) (Icc a b ×ˢ univ) := by
      simpa only [real_inner_self_eq_norm_sq] using (hHs.inner ℝ hHs).fun_smul hHs
    exact ((ContDiffOn.sum (s := Finset.univ) (fun j _ =>
      ((hρ j).clm_apply (hDH j)).const_smul (2 : ℝ))).add
      (ContDiffOn.sum (s := Finset.univ) (fun j _ => (hρ j).clm_apply ((hρ j).clm_apply hHs)))).sub
      hCube
  refine ⟨(hSelf.add hCurrent).add hPot, hF, ⟨hCs, ?_⟩, ⟨hHs, ?_⟩⟩
  · intro s hs x
    rw [interior_Icc] at hs
    have hT : s ∈ interior (Ioc 0 T) := by
      rw [interior_Ioc]
      exact ⟨ha.trans hs.1, hs.2.trans_le hb⟩
    have hBₛ := contDiff_torusLift_slice (hBs.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞)))
      (Ioo_subset_Icc_self hs)
    have hCₛ := contDiff_torusLift_slice (hCs.of_le (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞)))
      (Ioo_subset_Icc_self hs)
    simpa only [covLapCurv_eq_covLap_oneFormAct_add_curvatureHeatPotential S S.bracket hBₛ hCₛ x,
      G, P, add_assoc, add_comm (curvatureHeatPotential S S.bracket (B s) x (C s x))] using
      hSys.2.1.2 s hT x
  · intro s hs x
    rw [interior_Icc] at hs
    exact hSys.2.2.1.2 s (by
      rw [interior_Ioc]; exact ⟨ha.trans hs.1, hs.2.trans_le hb⟩) x

end CommutedEquation

omit [FiniteDimensional ℝ E] in
/-- Internal (L6921). Combine the four component equations into one flat
equation that uses the maximum norm across the two fields and directions. -/
theorem shortTime_classicalFlat_pi_prod {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {a b : ℝ} {u G : Fin 2 → ℝ → Torus2 → E} {v F : Fin 2 → ℝ → Torus2 → W}
    (hu : ∀ j, IsClassicalSolOn (fun s w x => flatLap w x + G j s x) (Icc a b) (u j))
    (hv : ∀ j, IsClassicalSolOn (fun s w x => flatLap w x + F j s x) (Icc a b) (v j)) :
    IsClassicalSolOn (fun s w x => flatLap w x + fun j => (G j s x, F j s x)) (Icc a b)
      (fun s x j => (u j s x, v j s x)) := by
  let z (s : ℝ) (x : Torus2) (j : Fin 2) := (u j s x, v j s x)
  have hz : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => z p.1 (torusProj p.2))
      (Icc a b ×ˢ univ) := contDiffOn_pi.mpr fun j => (hu j).1.prodMk (hv j).1
  refine ⟨hz, ?_⟩
  intro s hs x
  have hs' := interior_subset hs
  have hZ := contDiff_torusLift_slice (hz.of_le (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))) hs'
  apply hasDerivAt_pi.mpr
  intro j
  let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => E × W) j
  let l := (ContinuousLinearMap.fst ℝ E W).comp p
  let r := (ContinuousLinearMap.snd ℝ E W).comp p
  have hL := shortTime_flatLap_map l hZ x
  have hR := shortTime_flatLap_map r hZ x
  change flatLap (u j s) x = (flatLap (z s) x j).1 at hL
  change flatLap (v j s) x = (flatLap (z s) x j).2 at hR
  change HasDerivAt (fun s => z s x j) (flatLap (z s) x j + (G j s x, F j s x)) s
  rw [← show ((flatLap (z s) x j).1, (flatLap (z s) x j).2) = _ from Prod.mk.eta,
    ← hL, ← hR]
  exact ((hu j).2 s hs x).prodMk ((hv j).2 s hs x)

omit [FiniteDimensional ℝ E] in
/-- Internal (L6921). The flat zeroth-order coefficient only involves the
ordinary divergence and the square of the connection. -/
theorem shortTime_norm_covLapZerothOrder_le {𝔤 : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
    (act : 𝔤 →L[ℝ] E →L[ℝ] E) (B : Torus2 → OneFormVal 𝔤) (x : Torus2) :
    ‖covLapZerothOrder act B x‖ ≤ ‖act‖ * ‖divFlat B x‖ +
      2 * (‖act‖ * ‖B x‖) ^ 2 := by
  have hAct (i : Fin 2) : ‖act (B x i)‖ ≤ ‖act‖ * ‖B x‖ := (act.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (B x) i) (norm_nonneg _))
  have hSq (i : Fin 2) : ‖(act (B x i)).comp (act (B x i))‖ ≤ (‖act‖ * ‖B x‖) ^ 2 := by
    rw [pow_two]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hAct i) (hAct i) (norm_nonneg _) (mul_nonneg (norm_nonneg act) (norm_nonneg _)))
  simp only [covLapZerothOrder, Finset.sum_add_distrib, ← map_sum, divFlat]
  refine (norm_add_le _ _).trans (add_le_add (act.le_opNorm _) ?_)
  rw [Fin.sum_univ_two, two_mul]
  exact (norm_add_le _ _).trans (add_le_add (hSq 0) (hSq 1))

/-- Internal (L6921). Transport a weighted pointwise bound at a closed
half-window time to the inverse scale at its terminal time. -/
theorem shortTime_le_terminal_inverseScale {t s d y M : ℝ}
    (ht : 0 < t) (hs : s ∈ Icc (t / 2) t) (hd : 0 ≤ d) (hd₂ : d ≤ 2)
    (hM : 0 ≤ M) (hy : s ^ d * y ≤ M) : y ≤ 4 * M * t ^ (-d) := by
  have hs₀ : 0 < s := (half_pos ht).trans_le hs.1
  have hs₁ := Real.rpow_pos_of_pos hs₀ (-d)
  have hHalf := Real.rpow_le_rpow_of_nonpos (half_pos ht) hs.1 (neg_nonpos.mpr hd)
  have hPow : (2 : ℝ) ^ d ≤ 4 := by
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hd₂).trans_eq (by norm_num)
  have hInv : s ^ (-d) * s ^ d = 1 := by rw [← Real.rpow_add hs₀, neg_add_cancel, Real.rpow_zero]
  calc
    y = s ^ (-d) * (s ^ d * y) := by rw [← mul_assoc, hInv, one_mul]
    _ ≤ s ^ (-d) * M := mul_le_mul_of_nonneg_left hy hs₁.le
    _ ≤ (t / 2) ^ (-d) * M := mul_le_mul_of_nonneg_right hHalf hM
    _ = (2 : ℝ) ^ d * M * t ^ (-d) := by
      rw [Real.div_rpow ht.le (by norm_num), Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)),
        div_inv_eq_mul]
      ring
    _ ≤ 4 * M * t ^ (-d) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPow hM)
      (Real.rpow_nonneg ht.le _)

/-- Internal (L6921). Extract finite pointwise background profiles for the
flat coefficients, commutator, and differentiated curvature potential. -/
theorem exists_shortTime_backgroundProfiles {n : ℕ} {𝔤 V : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (S : YMHSetting n 𝔤 V) {κ U : ℝ}
    {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hκ : 0 < κ) (hU : 0 < U) (hB : IsDeterministicBackground S κ U B₀ B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc 0 U, ∀ x : Torus2,
      t ^ (κ / 2) * ‖B t x‖ ≤ M ∧ t ^ κ * ‖divFlat (B t) x‖ ≤ M ∧
      (∀ i j, t ^ ((1 + κ) / 2) * ‖curvature S (B t) x i j‖ ≤ M) ∧
      ∀ i, t ^ (1 + κ / 2) *
        ‖covD S.bracket (B t) i (fun y => curvature S (B t) y 0 1) x‖ ≤ M := by
  let Q (i : Fin 2) := ⨆ t ∈ Ioc 0 U, ⨆ x : Torus2,
    ENNReal.ofReal (t ^ (1 + κ / 2)) *
      ‖covD S.bracket (B t) i (fun y => curvature S (B t) y 0 1) x‖ₑ
  let A := ⨆ t ∈ Ioc 0 U, ⨆ x : Torus2,
    ENNReal.ofReal (t ^ ((1 + κ) / 2)) * ‖curvature S (B t) x 0 1‖ₑ
  have hQ (i : Fin 2) : Q i ≠ ⊤ := ((Finset.single_le_sum (f := Q)
    (fun _ _ => zero_le) (Finset.mem_univ i)).trans_lt hB.2.2).ne
  have hD (t : ℝ) (ht : t ∈ Ioc 0 U) (x : Torus2) (i : Fin 2) : t ^ (1 + κ / 2) *
      ‖covD S.bracket (B t) i (fun y => curvature S (B t) y 0 1) x‖ ≤ (Q i).toReal := by
    apply (ENNReal.ofReal_le_iff_le_toReal (hQ i)).mp
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), ofReal_norm]
    exact le_iSup_of_le t (le_iSup_of_le ht (le_iSup (fun y =>
      ENNReal.ofReal (t ^ (1 + κ / 2)) *
      ‖covD S.bracket (B t) i (fun z => curvature S (B t) z 0 1) y‖ₑ) x))
  have hDiv : ∃ D : ℝ, ∀ t ∈ Ioc 0 U, ∀ x, t ^ ((2 + κ) / 2) *
      ‖covDivCurvature S (B t) x‖ ≤ D := by
    refine ⟨(Q 1).toReal + (Q 0).toReal, fun t ht x => ?_⟩
    rw [show (2 + κ) / 2 = 1 + κ / 2 by ring]
    refine (mul_le_mul_of_nonneg_left (norm_oneFormVal_le _) (Real.rpow_nonneg ht.1.le _)).trans ?_
    rw [mul_add, covDivCurvature_apply_zero, covDivCurvature_apply_one, norm_neg]
    exact add_le_add (hD t ht x 1) (hD t ht x 0)
  obtain ⟨K, hK, hConn⟩ := exists_weighted_norm_ymFlow hκ hU hB.1.2.1 hDiv
  obtain ⟨D, hD₀, hFlat⟩ := exists_weighted_norm_divFlat_ymFlow hκ hU hB.1.2.1 hDiv
  let M := K + D + A.toReal + (Q 0).toReal + (Q 1).toReal
  have hA₀ : 0 ≤ A.toReal := ENNReal.toReal_nonneg
  have hQ₀ (i : Fin 2) : 0 ≤ (Q i).toReal := ENNReal.toReal_nonneg
  have hAM : A.toReal ≤ M := by dsimp only [M]; linarith [hQ₀ 0, hQ₀ 1]
  refine ⟨M, hA₀.trans hAM, fun t ht x => ⟨(hConn t ht x).trans ?_,
    (hFlat t ht x).trans ?_, ?_, fun i => (hD t ht x i).trans ?_⟩⟩
  · dsimp only [M]; linarith [hQ₀ 0, hQ₀ 1]
  · dsimp only [M]; linarith [hQ₀ 0, hQ₀ 1]
  · intro i j
    have h : t ^ ((1 + κ) / 2) * ‖curvature S (B t) x 0 1‖ ≤ A.toReal := by
      apply (ENNReal.ofReal_le_iff_le_toReal hB.2.1.ne).mp
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), ofReal_norm]
      exact le_iSup_of_le t (le_iSup_of_le ht (le_iSup (fun y =>
        ENNReal.ofReal (t ^ ((1 + κ) / 2)) * ‖curvature S (B t) y 0 1‖ₑ) x))
    fin_cases i <;> fin_cases j
    · simp [curvature_self, hA₀.trans hAM]
    · exact h.trans hAM
    · change t ^ ((1 + κ) / 2) * ‖curvature S (B t) x 1 0‖ ≤ M
      rw [curvature_swap S (B t) x 0 1, norm_neg]
      exact h.trans hAM
    · simp [curvature_self, hA₀.trans hAM]
  · dsimp only [M]
    fin_cases i
    · change (Q 0).toReal ≤ _
      linarith [hQ₀ 1]
    · change (Q 1).toReal ≤ _
      linarith [hQ₀ 0]

/-- Internal (L6921). Convert the fixed-point bound on a weighted flat
graph to the corresponding pointwise covariant value and first derivatives. -/
theorem shortTime_covD_le_of_weightedFirst {𝔤 W : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (act : 𝔤 →L[ℝ] W →L[ℝ] W) {t a κ M : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (hκ : κ ≤ 1)
    (B : Torus2 → OneFormVal 𝔤) (J : torusC1Submodule W) (x : Torus2)
    (hB : t ^ (κ / 2) * ‖B x‖ ≤ M) (hJ : ‖roughJetWeight (a / 2) t J‖ ≤ 1) :
    t ^ (a / 2) * ‖J.1.1 x‖ ≤ 1 ∧ ∀ j : Fin 2,
      t ^ ((1 + a) / 2) * ‖covD ((ContinuousLinearMap.coeLM ℝ).comp act.toLinearMap)
        B j J.1.1 x‖ ≤ 1 + ‖act‖ * M := by
  obtain ⟨hV, hD⟩ := pointwise_le_of_norm_roughJetWeight_le ht.le J hJ x
  have hM : 0 ≤ M := (mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _)).trans hB
  have hRepr (j : Fin 2) : ‖act (B x j) (J.1.1 x)‖ ≤ ‖act‖ * ‖B x‖ * ‖J.1.1 x‖ :=
    ((act (B x j)).le_opNorm _).trans (mul_le_mul_of_nonneg_right ((act.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (B x) j) (norm_nonneg act))) (norm_nonneg _))
  refine ⟨hV, fun j => ?_⟩
  have h₁ : t ^ ((1 - κ) / 2) ≤ 1 := Real.rpow_le_one ht.le ht₁ (by linarith)
  have h₂ : t ^ ((1 + a) / 2) = t ^ ((1 - κ) / 2) * t ^ (κ / 2) * t ^ (a / 2) := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]
    ring_nf
  have hD' : t ^ ((1 + a) / 2) * ‖torusPartial j J.1.1 x‖ ≤ 1 := by
    rw [show (1 + a) / 2 = a / 2 + 1 / 2 by ring]
    exact hD j
  change t ^ ((1 + a) / 2) * ‖torusPartial j J.1.1 x + act (B x j) (J.1.1 x)‖ ≤ _
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_nonneg ht.le _)).trans ?_
  rw [mul_add]
  refine add_le_add hD' ((mul_le_mul_of_nonneg_left (hRepr j) (Real.rpow_nonneg ht.le _)).trans ?_)
  rw [h₂]
  calc
    _ = ‖act‖ * ((t ^ ((1 - κ) / 2) * (t ^ (κ / 2) * ‖B x‖)) *
        (t ^ (a / 2) * ‖J.1.1 x‖)) := by ring
    _ ≤ ‖act‖ * ((1 * M) * 1) := by gcongr
    _ = _ := by ring

/-- Internal (L6921). A finite continuity norm bounds the weighted pointwise
sum of the ordered words of each of its three lengths. -/
theorem shortTime_weightedForceJet_le_of_continuityNorm {𝔤 W : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (act : 𝔤 →ₗ[ℝ] W →ₗ[ℝ] W) {T a : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {v : ℝ → Torus2 → W}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => v z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hFin : deterministicContinuityNorm act B T a v < ⊤)
    (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) (j : Fin 3) :
    t ^ ((((j : ℕ) : ℝ) + a) / 2) * deterministicForceJetSize act (B t) (v t) x j ≤
      (deterministicContinuityNorm act B T a v).toReal := by
  apply (ENNReal.ofReal_le_iff_le_toReal hFin.ne).mp
  refine le_trans ?_ (deterministicContinuityNorm_compare_pointwise_jets act hT hB hv).1
  exact le_iSup_of_le j (le_iSup_of_le t (le_iSup_of_le ht (le_iSup (fun y : Torus2 =>
    ENNReal.ofReal (t ^ ((((j : ℕ) : ℝ) + a) / 2) *
      deterministicForceJetSize act (B t) (v t) y j)) x)))

section CurvaturePotential
variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (L6921). In the first derivative of the curvature potential,
either the curvature or the connection correction takes the derivative. -/
theorem shortTime_norm_covD_curvaturePotential_le (S : YMHSetting n 𝔤 V)
    {B C : Torus2 → OneFormVal 𝔤}
    (hB : ContDiff ℝ (⊤ : ℕ∞) (B ∘ torusProj))
    (hC : ContDiff ℝ (⊤ : ℕ∞) (C ∘ torusProj)) (j : Fin 2) (x : Torus2) :
    let f := fun y => curvature S B y 0 1
    let ρ := oneFormAct S.bracket
    ‖covD ρ B j (fun y => curvatureHeatPotential S S.bracket B y (C y)) x‖ ≤
      8 * ‖S.bracket.toContinuousBilinearMap‖ *
        (‖f x‖ * (‖covD ρ B 0 C x‖ + ‖covD ρ B 1 C x‖) +
          (‖covD S.bracket B 0 f x‖ + ‖covD S.bracket B 1 f x‖) * ‖C x‖) := by
  intro f ρ
  have hf (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a ^ 2 + b ^ 2) ≤ a + b :=
    Real.sqrt_le_iff.mpr ⟨add_nonneg ha hb, by nlinarith [mul_nonneg ha hb]⟩
  have h := norm_covariantDerivativeWord_curvatureHeatPotential_le S S.bracket S.bracket_act
    hB hC [j] x
  simp only [List.length_cons, List.length_nil, zero_add, pow_one, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.reduceSub, Nat.sub_zero,
    scalarWordCurvatureRate, covariantWordEnergy, covariantDerivativeWords,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero,
    covariantDerivativeWord, Real.sqrt_sq_eq_abs, abs_norm] at h
  refine h.trans ?_
  dsimp only [f, ρ]
  calc
    _ ≤ 2 * ((4 * ‖S.bracket.toContinuousBilinearMap‖ * ‖curvature S B x 0 1‖) *
        (‖covD (oneFormAct S.bracket) B 0 C x‖ + ‖covD (oneFormAct S.bracket) B 1 C x‖) +
        (4 * ‖S.bracket.toContinuousBilinearMap‖ *
          (‖covD S.bracket B 0 f x‖ + ‖covD S.bracket B 1 f x‖)) * ‖C x‖) := by
      gcongr <;> exact hf _ _ (norm_nonneg _) (norm_nonneg _)
    _ = _ := by ring

end CurvaturePotential
/-- Internal (L6921). Bound the flat commuted equation at a point using
the normalized value and derivative scales on the window. -/
theorem shortTime_normalizedFlatForce_le {𝔤 W : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (act : 𝔤 →L[ℝ] W →L[ℝ] W) (B : Torus2 → OneFormVal 𝔤)
    (v : Fin 2 → Torus2 → W) (L : Fin 2 → 𝔤) (z : W) (x : Torus2) (j : Fin 2)
    {M P Q J K : ℝ} (hM : 1 ≤ M) (hAct : ‖act‖ ≤ M) (hP : 1 ≤ P) (hPQ : P ^ 2 ≤ Q)
    (hJ : 0 ≤ J) (hB : ‖B x‖ ≤ M * P) (hDiv : ‖divFlat B x‖ ≤ M * P ^ 2)
    (hL : ∀ i, ‖L i‖ ≤ M * P * Q) (hV : ∀ i, ‖v i x‖ ≤ M)
    (hD : ∀ i, ‖torusPartial i (v j) x‖ ≤ J) (hZ : ‖z‖ ≤ K * (P ^ 2 * J + Q ^ 2)) :
    ‖(∑ i, covLapFirstOrder act B i x (torusPartial i (v j) x)) +
      covLapZerothOrder act B x (v j x) + z +
      curvatureContraction ((ContinuousLinearMap.coeLM ℝ).comp act.toLinearMap) L
        (fun i => v i x)‖ ≤ (4 * M ^ 2 + M ^ 3 + 2 * M ^ 5 + 4 * M ^ 3 + K) *
          (P ^ 2 * J + Q ^ 2) := by
  have hM₀ := zero_le_one.trans hM
  have hP₀ := zero_le_one.trans hP
  have hP₁ : P ≤ P ^ 2 := by nlinarith [mul_nonneg hP₀ (sub_nonneg.mpr hP)]
  have hQ : 1 ≤ Q := hP.trans (hP₁.trans hPQ)
  have hQ₀ := zero_le_one.trans hQ
  have hGrad (i : Fin 2) : ‖covLapFirstOrder act B i x (torusPartial i (v j) x)‖ ≤
      (2 * M * (M * (P ^ 2))) * J := by
    rw [covLapFirstOrder, smul_apply, norm_smul, Real.norm_of_nonneg zero_le_two]
    refine (mul_le_mul_of_nonneg_left ((act (B x i)).le_opNorm _) zero_le_two).trans ?_
    calc
      _ ≤ 2 * ((‖act‖ * ‖B x‖) * ‖torusPartial i (v j) x‖) := by
        gcongr
        exact (act.le_opNorm _).trans (by gcongr; exact PiLp.norm_apply_le _ _)
      _ ≤ 2 * ((M * (M * P ^ 2)) * J) := by
        have hB' := hB.trans (mul_le_mul_of_nonneg_left hP₁ hM₀)
        gcongr
        exact hD i
      _ = _ := by ring
  have hZero : ‖covLapZerothOrder act B x (v j x)‖ ≤ (M ^ 3 + 2 * M ^ 5) * Q ^ 2 := by
    refine ((covLapZerothOrder act B x).le_opNorm _).trans ?_
    have hPow : P ^ 2 ≤ Q ^ 2 := hPQ.trans (by nlinarith [mul_nonneg hQ₀ (sub_nonneg.mpr hQ)])
    calc
      _ ≤ (‖act‖ * ‖divFlat B x‖ + 2 * (‖act‖ * ‖B x‖) ^ 2) * ‖v j x‖ := by
        gcongr
        exact shortTime_norm_covLapZerothOrder_le act B x
      _ ≤ (M * (M * P ^ 2) + 2 * (M * (M * P)) ^ 2) * M := by
        gcongr
        exact hV j
      _ = (M ^ 3 + 2 * M ^ 5) * P ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hComm (i : Fin 2) : ‖act (L i) (v i x)‖ ≤ M ^ 3 * Q ^ 2 := by
    refine ((act (L i)).le_opNorm _).trans ?_
    calc
      _ ≤ (‖act‖ * ‖L i‖) * ‖v i x‖ := by gcongr; exact act.le_opNorm _
      _ ≤ (M * (M * Q * Q)) * M := by
        have hL' := (hL i).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hP₁.trans hPQ) hM₀) hQ₀)
        gcongr
        exact hV i
      _ = _ := by ring
  have hSum := (norm_sum_le Finset.univ fun i => covLapFirstOrder act B i x
    (torusPartial i (v j) x)).trans (Finset.sum_le_sum fun i _ => hGrad i)
  have hC : ‖curvatureContraction ((ContinuousLinearMap.coeLM ℝ).comp act.toLinearMap) L
      (fun i => v i x)‖ ≤ 4 * M ^ 3 * Q ^ 2 := by
    simp only [curvatureContraction, Fin.sum_univ_two, norm_smul, Real.norm_of_nonneg zero_le_two]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (hComm 0) (hComm 1)))
      zero_le_two).trans_eq (by ring)
  have hJₐ := mul_nonneg (sq_nonneg P) hJ
  have hQₐ := sq_nonneg Q
  calc
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add hSum hZero)) hZ)) hC)
    _ = 4 * M ^ 2 * (P ^ 2 * J) + (M ^ 3 + 2 * M ^ 5) * Q ^ 2 +
        K * (P ^ 2 * J + Q ^ 2) + 4 * M ^ 3 * Q ^ 2 := by simp only [Fin.sum_univ_two]; ring
    _ ≤ 4 * M ^ 2 * (P ^ 2 * J + Q ^ 2) + (M ^ 3 + 2 * M ^ 5) * (P ^ 2 * J + Q ^ 2) +
        K * (P ^ 2 * J + Q ^ 2) + 4 * M ^ 3 * (P ^ 2 * J + Q ^ 2) := by gcongr <;> linarith
    _ = _ := by ring
section CoupledGradient
variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
noncomputable local instance shortTimeOneFormEndNorm :
    NormedAddCommGroup (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
noncomputable local instance shortTimeOneFormEndSpace : NormedSpace ℝ
    (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) := ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)
/-- Internal (L6921). The normalized connection and Higgs gradients based
at the terminal time `t` of a positive half-window. -/
@[expose] noncomputable def shortTime_systemGradient (S : YMHSetting n 𝔤 V) (κ t : ℝ)
    (B C : ℝ → Torus2 → OneFormVal 𝔤) (H : ℝ → Torus2 → V) (s : ℝ) (x : Torus2)
    (j : Fin 2) : OneFormVal 𝔤 × V :=
  (t ^ (1 / 2 : ℝ) • covD (oneFormAct S.bracket) (B s) j (C s) x,
    t ^ ((1 + κ) / 2) • covD (higgsAct S) (B s) j (H s) x)

/-- Internal (L6921). The exact forcing of the coupled normalized gradient
equation with flat principal part. -/
@[expose] noncomputable def shortTime_systemGradientForce (S : YMHSetting n 𝔤 V) (κ t : ℝ)
    (B C : ℝ → Torus2 → OneFormVal 𝔤) (H : ℝ → Torus2 → V) (s : ℝ) (x : Torus2)
    (j : Fin 2) : OneFormVal 𝔤 × V :=
  let ρC := oneFormAct S.bracket
  let ρH := higgsAct S
  let wC := fun i y => (shortTime_systemGradient S κ t B C H s y i).1
  let wH := fun i y => (shortTime_systemGradient S κ t B C H s y i).2
  let G := fun y => deterministicConnectionForce S (B s) (C s) (H s) y +
    curvatureHeatPotential S S.bracket (B s) y (C s y)
  let F := deterministicHiggsForce S (B s) (C s) (H s)
  let row := fun i => curvature S (B s) x j i
  ((∑ i, covLapFirstOrder ρC.toContinuousBilinearMap (B s) i x (torusPartial i (wC j) x)) +
      covLapZerothOrder ρC.toContinuousBilinearMap (B s) x (wC j x) +
      t ^ (1 / 2 : ℝ) • covD ρC (B s) j G x + curvatureContraction ρC row (fun i => wC i x),
    (∑ i, covLapFirstOrder S.ρStar.toContinuousLinearMap (B s) i x (torusPartial i (wH j) x)) +
      covLapZerothOrder S.ρStar.toContinuousLinearMap (B s) x (wH j x) +
      t ^ ((1 + κ) / 2) • covD ρH (B s) j F x + curvatureContraction ρH row (fun i => wH i x))

/-- Internal (L6921). The normalized connection and Higgs gradients satisfy
the coupled flat equation on each positive closed half-window. -/
theorem shortTime_systemGradient_classical (S : YMHSetting n 𝔤 V) {κ t T : ℝ}
    (ht : 0 < t) (htT : t ≤ T)
    {B C : ℝ → Torus2 → OneFormVal 𝔤} {H : ℝ → Torus2 → V} {H₀ : TestDual V}
    (hB : IsYMFlowOn S (Ioc 0 T) B) (hSol : IsDeterministicSystemSol S T B C H H₀) :
    let v := shortTime_systemGradient S κ t B C H
    let F := shortTime_systemGradientForce S κ t B C H
    IsClassicalSolOn (fun s w x => flatLap w x + F s x) (Icc (t / 2) t) v ∧
      ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => F z.1 (torusProj z.2))
        (Icc (t / 2) t ×ˢ univ) := by
  intro v F
  have hpos := half_pos ht
  have hlt := half_lt_self ht
  rcases shortTime_covariantSystem_slab S hpos hlt htT hB hSol with ⟨hG, hF, hC, hH⟩
  have hCj (j : Fin 2) := isClassicalSolOn_shortTime_normalizedCovD_flat S
    (oneFormAct S.bracket).toContinuousBilinearMap (oneFormAct_bracket S S.bracket S.bracket_act)
    hpos hlt htT hB hG hC (t ^ (1 / 2 : ℝ)) j
  have hHj (j : Fin 2) := isClassicalSolOn_shortTime_normalizedCovD_flat S
    S.ρStar.toContinuousLinearMap S.ρStar_act hpos hlt htT hB hF hH (t ^ ((1 + κ) / 2)) j
  refine ⟨shortTime_classicalFlat_pi_prod (fun j => (hCj j).1) (fun j => (hHj j).1), ?_⟩
  exact continuousOn_pi.mpr fun j => (hCj j).2.prodMk (hHj j).2

omit [FiniteDimensional ℝ 𝔤] in
private theorem shortTime_terminal_action_le {J : Type*}
    [NormedAddCommGroup J] [NormedSpace ℝ J] (act : 𝔤 →L[ℝ] J →L[ℝ] J)
    {t κ L : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (hκ : κ ≤ 1) (B : OneFormVal 𝔤)
    (hB : t ^ (κ / 2) * ‖B‖ ≤ L) (i : Fin 2) :
    t ^ (1 / 2 : ℝ) * ‖act (B i)‖ ≤ ‖act‖ * L := by
  have hPow := Real.rpow_le_rpow_of_exponent_ge ht ht₁ (show κ / 2 ≤ 1 / 2 by linarith)
  calc
    _ ≤ t ^ (κ / 2) * (‖act‖ * ‖B‖) := mul_le_mul hPow ((act.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le B i) (norm_nonneg act)))
      (norm_nonneg _) (Real.rpow_nonneg ht.le _)
    _ = ‖act‖ * (t ^ (κ / 2) * ‖B‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hB (norm_nonneg act)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem shortTime_terminal_project_le {J : Type*}
    [NormedAddCommGroup J] [NormedSpace ℝ J]
    (p : (Fin 2 → OneFormVal 𝔤 × V) →L[ℝ] J) (hp : ∀ z, ‖p z‖ ≤ ‖z‖)
    {t K : ℝ} (ht : 0 < t) {v : Torus2 → Fin 2 → OneFormVal 𝔤 × V}
    (hv : ContDiff ℝ 1 (v ∘ torusProj)) (x : Torus2) (i : Fin 2)
    (h : t ^ (1 / 2 : ℝ) * ‖torusPartial i v x‖ ≤ K) :
    t ^ (1 / 2 : ℝ) * ‖torusPartial i (fun y => p (v y)) x‖ ≤ K := by
  rw [torusPartial_clm_comp p hv]
  exact (mul_le_mul_of_nonneg_left (hp _) (Real.rpow_nonneg ht.le _)).trans h

/-- Internal (L6921). A uniform estimate for the explicit coupled forcing
gives both finite deterministic continuity norms on a common short interval. -/
theorem exists_shortTime_finiteJets_of_systemGradientForce (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1)
    {B₀ : TestDual (OneFormVal 𝔤)} {B C : ℝ → Torus2 → OneFormVal 𝔤}
    {H : ℝ → Torus2 → V} {H₀ : TestDual V}
    (hB : IsDeterministicBackground S κ T B₀ B) (hSol : IsDeterministicSystemSol S T B C H H₀)
    {M A D : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hFirst : ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      ‖C t x‖ ≤ M ∧ t ^ (κ / 2) * ‖H t x‖ ≤ M ∧ ∀ j : Fin 2,
        ‖shortTime_systemGradient S κ t B C H t x j‖ ≤ M)
    (hForce : ∀ t ∈ Ioc 0 T, ∀ s ∈ Icc (t / 2) t, ∀ x,
      let v := shortTime_systemGradient S κ t B C H s
      ‖shortTime_systemGradientForce S κ t B C H s x‖ ≤
        D * t ^ (-κ) * max ‖v x‖ (⨆ i : Fin 2, ‖torusPartial i v x‖) + A / t) :
    ∃ W ∈ Ioc 0 T,
      deterministicContinuityNorm (oneFormAct S.bracket) B W 0 C < ⊤ ∧
      deterministicContinuityNorm (higgsAct S) B W κ H < ⊤ := by
  let v := fun t => shortTime_systemGradient S κ t B C H
  let F := fun t => shortTime_systemGradientForce S κ t B C H
  have hSolₜ (t : ℝ) (ht : t ∈ Ioc 0 T) :=
    shortTime_systemGradient_classical (κ := κ) S ht.1 ht.2 hB.1.2.1 hSol
  have hcAt (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) (j : Fin 2) :
      t ^ (1 / 2 : ℝ) * ‖covD (oneFormAct S.bracket) (B t) j (C t) x‖ ≤ M := by
    simpa only [v, shortTime_systemGradient, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)] using
      (norm_fst_le (v t t x j)).trans ((hFirst t ht x).2.2 j)
  have hhAt (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) (j : Fin 2) :
      t ^ ((1 + κ) / 2) * ‖covD (higgsAct S) (B t) j (H t) x‖ ≤ M := by
    simpa only [v, shortTime_systemGradient, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)] using
      (norm_snd_le (v t t x j)).trans ((hFirst t ht x).2.2 j)
  have hLeft (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) : ‖v t (t / 2) x‖ ≤ 4 * M := by
    let s := t / 2
    have hs : s ∈ Ioc 0 T := ⟨half_pos ht.1, (half_le_self ht.1.le).trans ht.2⟩
    have hs' : s ∈ Icc (t / 2) t := ⟨le_rfl, half_le_self ht.1.le⟩
    have hScale (d y : ℝ) (hd : 0 ≤ d) (hd₂ : d ≤ 2) (hy : s ^ d * y ≤ M) :
        t ^ d * y ≤ 4 * M := by
      have hraw := shortTime_le_terminal_inverseScale ht.1 hs' hd hd₂ hM hy
      refine (mul_le_mul_of_nonneg_left hraw (Real.rpow_nonneg ht.1.le _)).trans_eq ?_
      rw [mul_left_comm, ← Real.rpow_add ht.1, add_neg_cancel, Real.rpow_zero, mul_one]
    apply (pi_norm_le_iff_of_nonempty _).mpr
    intro j
    change max ‖_ • covD (oneFormAct S.bracket) _ j _ x‖
      ‖_ • covD (higgsAct S) _ j _ x‖ ≤ 4 * M
    simp only [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    exact max_le (hScale _ _ (by norm_num) (by norm_num) (hcAt s hs x j))
      (hScale _ _ (by linarith) (by linarith) (hhAt s hs x j))
  have hα : 0 < 1 / 2 - κ := sub_pos.mpr hκ'
  obtain ⟨W, hW, K, hK, hTerm⟩ := exists_shortTime_terminalPartials_le_of_flat hT hT₁ hα
    hA hD (mul_nonneg (by norm_num) hM) v F (fun t ht => (hSolₜ t ht).1.1)
    (fun t ht => (hSolₜ t ht).2) (fun t ht s hs x => (hSolₜ t ht).1.2 s
      (by rwa [interior_Icc]) x) hLeft (by
        intro t ht s hs x
        rw [show 1 / 2 - κ - 1 / 2 = -κ by ring]
        exact hForce t ht s hs x)
  have hSubset : Ioc 0 W ⊆ Ioc 0 T := fun _ ht => ⟨ht.1, ht.2.trans hW.2⟩
  have hSub := prod_mono hSubset (Subset.rfl (s := (univ : Set (Fin 2 → ℝ))))
  obtain ⟨L, hL, hBg⟩ := exists_shortTime_backgroundProfiles S hκ hT hB
  let actC := (oneFormAct S.bracket).toContinuousBilinearMap
  let actH := S.ρStar.toContinuousLinearMap
  have hρC : (ContinuousLinearMap.coeLM ℝ).comp actC.toLinearMap = oneFormAct S.bracket := by
    apply LinearMap.ext; intro X; apply LinearMap.ext; intro u; rfl
  have hκ₁ : κ ≤ 1 := by linarith
  have hSlice (t : ℝ) (ht : t ∈ Ioc 0 W) : ContDiff ℝ 1 (v t t ∘ torusProj) :=
    contDiff_torusLift_slice ((hSolₜ t (hSubset ht)).1.1.of_le
      (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))) (show t ∈ Icc (t / 2) t from
        ⟨half_le_self ht.1.le, le_rfl⟩)
  refine ⟨W, hW, ?_, ?_⟩
  · refine shortTime_finiteJets_of_terminalCovGradient actC (a := 0) (B := B) (v := C)
      hW.1 (hB.1.2.1.1.mono hSub)
      (hSol.2.1.1.mono hSub) hK (mul_nonneg (ContinuousLinearMap.opNorm_nonneg actC) hL) hM
      ?_ ?_ ?_ ?_
    · intro t ht x
      simpa using (hFirst t (hSubset ht) x).1
    · intro t ht x i
      exact shortTime_terminal_action_le actC ht.1 ((hSubset ht).2.trans hT₁) hκ₁
        (B t x) (hBg t (hSubset ht) x).1 i
    · intro t ht x j
      simpa only [add_zero, hρC] using hcAt t (hSubset ht) x j
    · intro t ht x i j
      let p := (ContinuousLinearMap.fst ℝ (OneFormVal 𝔤) V).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => OneFormVal 𝔤 × V) j)
      simpa only [add_zero, hρC, p, v, shortTime_systemGradient, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.proj_apply] using
        shortTime_terminal_project_le p (fun z =>
        (norm_fst_le (z j)).trans (norm_le_pi_norm z j)) ht.1 (hSlice t ht) x i (hTerm t ht x i)
  · refine shortTime_finiteJets_of_terminalCovGradient actH (a := κ) (B := B) (v := H)
      hW.1 (hB.1.2.1.1.mono hSub)
      (hSol.2.2.1.1.mono hSub) hK (mul_nonneg (norm_nonneg actH) hL) hM
      (fun t ht x => (hFirst t (hSubset ht) x).2.1)
      (fun t ht x => shortTime_terminal_action_le actH ht.1 ((hSubset ht).2.trans hT₁) hκ₁
        (B t x) (hBg t (hSubset ht) x).1)
      (fun t ht x j => hhAt t (hSubset ht) x j) ?_
    intro t ht x i j
    let p := (ContinuousLinearMap.snd ℝ (OneFormVal 𝔤) V).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => OneFormVal 𝔤 × V) j)
    exact shortTime_terminal_project_le p (fun z =>
      (norm_snd_le (z j)).trans (norm_le_pi_norm z j)) ht.1 (hSlice t ht) x i (hTerm t ht x i)

/-- Internal (L6921). The fixed-point graph and the two finite linear norms
give the weighted value and first covariant jet of the total fields. -/
theorem exists_shortTime_systemGradient_first_le (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1)
    {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsDeterministicBackground S κ T B₀ B) {L Lreg : ℝ → Torus2 → V}
    {L₀ Lreg₀ : TestDual V}
    (hL : IsCovHeatPropagation (higgsAct S) κ T B L₀ L)
    (hLreg : IsCovHeatPropagation (higgsAct S) κ T B Lreg₀ Lreg)
    (hLfin : deterministicContinuityNorm (higgsAct S) B T κ L < ⊤)
    (hLregfin : deterministicContinuityNorm (higgsAct S) B T κ Lreg < ⊤)
    (JC : ℝ → torusC1Submodule (OneFormVal 𝔤)) (JR : ℝ → torusC1Submodule V)
    (hFirst : ∀ t ∈ Ioc 0 T, ‖(roughJetWeight 0 t (JC t), roughJetWeight (κ / 2) t (JR t))‖ ≤ 1) :
    let C (t : ℝ) : Torus2 → OneFormVal 𝔤 := (JC t).1.1
    let H := L + Lreg + (fun t => (JR t).1.1 : ℝ → Torus2 → V)
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      ‖C t x‖ ≤ M ∧ t ^ (κ / 2) * ‖H t x‖ ≤ M ∧ ∀ j : Fin 2,
        ‖shortTime_systemGradient S κ t B C H t x j‖ ≤ M := by
  intro C H
  obtain ⟨N, hN, hBg⟩ := exists_shortTime_backgroundProfiles S hκ hT hB
  let ρ := higgsAct S
  let actC := (oneFormAct S.bracket).toContinuousBilinearMap
  let actH := S.ρStar.toContinuousLinearMap
  let ML := (deterministicContinuityNorm ρ B T κ L).toReal
  let MR := (deterministicContinuityNorm ρ B T κ Lreg).toReal
  let M := 1 + ‖actC‖ * N + ‖actH‖ * N + ML + MR
  have hC₀ := mul_nonneg (ContinuousLinearMap.opNorm_nonneg actC) hN
  have hH₀ := mul_nonneg (norm_nonneg actH) hN
  have hML : 0 ≤ ML := ENNReal.toReal_nonneg; have hMR : 0 ≤ MR := ENNReal.toReal_nonneg
  have hρC : (ContinuousLinearMap.coeLM ℝ).comp actC.toLinearMap = oneFormAct S.bracket := by
    apply LinearMap.ext; intro X; apply LinearMap.ext; intro u; rfl
  refine ⟨M, by dsimp only [M]; linarith, fun t ht x => ?_⟩
  have hκ₁ : κ ≤ 1 := by linarith
  obtain ⟨hCV, hCD⟩ := shortTime_covD_le_of_weightedFirst actC (a := 0) ht.1 (ht.2.trans hT₁) hκ₁
    (B t) (JC t) x (hBg t ht x).1
    (by simpa only [zero_div] using (norm_fst_le _).trans (hFirst t ht))
  obtain ⟨hRV, hRD⟩ := shortTime_covD_le_of_weightedFirst actH (a := κ) ht.1 (ht.2.trans hT₁) hκ₁
    (B t) (JR t) x (hBg t ht x).1 ((norm_snd_le _).trans (hFirst t ht))
  have hv {u : ℝ → Torus2 → V} {u₀ : TestDual V} (hu : IsCovHeatPropagation ρ κ T B u₀ u)
      (hf : deterministicContinuityNorm ρ B T κ u < ⊤) :=
    shortTime_weightedForceJet_le_of_continuityNorm ρ hT hB.1.2.1.1 hu.1.1 hf t ht x
  have hLV := hv hL hLfin 0; have hLRV := hv hLreg hLregfin 0
  simp only [Fin.val_zero, Nat.cast_zero, zero_add, deterministicForceJetSize,
    covariantDerivativeWords, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    covariantDerivativeWord] at hLV hLRV
  have hDeriv {u : ℝ → Torus2 → V} {u₀ : TestDual V} (hu : IsCovHeatPropagation ρ κ T B u₀ u)
      (hf : deterministicContinuityNorm ρ B T κ u < ⊤) (j : Fin 2) := by
    have hh := hv hu hf 1; simp only [Fin.val_one, Nat.cast_one, deterministicForceJetSize,
      covariantDerivativeWords, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, covariantDerivativeWord] at hh
    have h : ‖covD ρ (B t) j (u t) x‖ ≤
      ‖covD ρ (B t) 0 (u t) x‖ + ‖covD ρ (B t) 1 (u t) x‖ := by
        fin_cases j
        · exact le_add_of_nonneg_right (norm_nonneg _)
        · exact le_add_of_nonneg_left (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg ht.1.le ((1 + κ) / 2))).trans hh
  have hLₛ := (contDiff_torusLift_slice (hL.1.1.of_le
    (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))) ht).differentiable one_ne_zero
  have hLRₛ := (contDiff_torusLift_slice (hLreg.1.1.of_le
    (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))) ht).differentiable one_ne_zero
  have hRₛ : Differentiable ℝ ((JR t).1.1 ∘ torusProj) := fun y => ((JR t).2 y).differentiableAt
  refine ⟨by simpa using hCV.trans (show 1 ≤ M by dsimp only [M]; linarith), ?_, fun j => ?_⟩
  · refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)) (Real.rpow_nonneg ht.1.le _)).trans ?_
    rw [mul_add, mul_add]; dsimp only [M, ML, MR]; linarith
  · simp only [shortTime_systemGradient, norm_prod_le_iff, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    refine ⟨by simpa only [add_zero, hρC] using (hCD j).trans (show 1 + ‖actC‖ * N ≤ M by
      dsimp only [M]; linarith), ?_⟩
    change t ^ ((1 + κ) / 2) * ‖covD ρ (B t) j (L t + Lreg t + (JR t).1.1) x‖ ≤ M
    have hAdd := covD_add_of_differentiable ρ (B t) (u := L t + Lreg t) (hLₛ.add hLRₛ) hRₛ j x
    change covD ρ (B t) j (L t + Lreg t + (JR t).1.1) x = _ at hAdd
    have hAdd' := covD_add_of_differentiable ρ (B t) hLₛ hLRₛ j x
    change covD ρ (B t) j (L t + Lreg t) x = _ at hAdd'
    rw [hAdd, hAdd']; refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)) (Real.rpow_nonneg ht.1.le _)).trans ?_
    rw [mul_add, mul_add]; dsimp only [M, ML, MR]
    have hRj := hRD j
    change t ^ ((1 + κ) / 2) * ‖covD ρ (B t) j (JR t).1.1 x‖ ≤ 1 + ‖actH‖ * N at hRj
    linarith [hDeriv hL hLfin j, hDeriv hLreg hLregfin j]
end CoupledGradient
end YangMillsGlobal.Proofs
end
