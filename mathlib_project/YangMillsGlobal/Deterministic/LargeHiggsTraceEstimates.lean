/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Deterministic.System

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import YangMillsGlobal.Deterministic.HiggsEvolution
import YangMillsGlobal.Deterministic.RestartEstimates
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.RoughStartScalarLp
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.SYMHEps.ZeroTimeHeatPairing
import YangMillsGlobal.YMFlow.ContinuationComparison
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel

/-! # Strong initial traces for the large Higgs estimates

The Bochner dissipation and scalar heat comparison up to the strong `Lʳ` trace,
for an existing large Higgs solution (L6994–7045 of `Yang-Mills_Global.tex`).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal.Proofs

section Trace

variable {V : Type*} [NormedAddCommGroup V]

private theorem trace_exponent_one_le {p : ℝ} (hp : 1 ≤ p) : 1 ≤ ENNReal.ofReal p := by
  simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp

private theorem trace_eLpNorm_eq_integral {f : Torus2 → V} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    eLpNorm f (ENNReal.ofReal p) volume = ENNReal.ofReal ((∫ x, ‖f x‖ ^ p) ^ (1 / p)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by simp [hp]) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, one_div]

private theorem trace_norm_eq_integral {f : Torus2 → V} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    (eLpNorm f (ENNReal.ofReal p) volume).toReal = (∫ x, ‖f x‖ ^ p) ^ (1 / p) := by
  rw [trace_eLpNorm_eq_integral hp hf, ENNReal.toReal_ofReal]
  exact Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _

private theorem trace_integral_eq_norm_rpow {f : Torus2 → V} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    (∫ x, ‖f x‖ ^ p) = (eLpNorm f (ENNReal.ofReal p) volume).toReal ^ p := by
  rw [trace_norm_eq_integral hp hf, ← Real.rpow_mul (integral_nonneg fun _ => by positivity),
    one_div_mul_cancel hp.ne', Real.rpow_one]

variable [InnerProductSpace ℝ V]

private theorem largeHiggs_slice_memLp {T : ℝ} {h : ℝ → Torus2 → V}
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => h z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) {s : ℝ} (hs : s ∈ Ioc 0 T) (p : ℝ≥0∞) : MemLp (h s) p volume :=
  ((continuous_of_continuous_comp_torusProj
    (contDiff_torus_slice_of_contDiffOn_lift hh hs).continuous).memLp_top_of_hasCompactSupport
      (.of_compactSpace _) volume).mono_exponent le_top

private theorem largeHiggs_trace_mono_exponent {r T : ℝ} {h : ℝ → Torus2 → V} {h₀ : Torus2 → V}
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => h z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) (htrace : HasLpInitialTrace r T h h₀) {p : ℝ≥0∞}
    (hp₁ : 1 ≤ p) (hp : p ≤ ENNReal.ofReal r) :
    MemLp h₀ p volume ∧ Tendsto (fun s => eLpNorm (h s - h₀) p volume)
      (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
  refine ⟨htrace.1.mono_exponent hp, ?_⟩
  let M := (volume (univ : Set Torus2)) ^ (1 / p.toReal - 1 / (ENNReal.ofReal r).toReal)
  have hM : M ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg
    (sub_nonneg.mpr (one_div_le_one_div_of_le
      (ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hp₁))
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hp))
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hp))) (measure_ne_top _ _)
  have hlim : Tendsto (fun s => eLpNorm (h s - h₀) (ENNReal.ofReal r) volume * M)
      (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const htrace.2 (Or.inr hM)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall fun _ => bot_le
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp
      ((largeHiggs_slice_memLp hh hs _).sub htrace.1).aestronglyMeasurable

private theorem largeHiggs_trace_integral_continuous {r T p : ℝ} {h : ℝ → Torus2 → V}
    {h₀ : Torus2 → V} (hp : 1 ≤ p) (hpr : p ≤ r) (hT : 0 < T)
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => h z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) (htrace : HasLpInitialTrace r T h h₀) (hzero : h 0 = h₀) :
    ContinuousOn (fun s => ∫ x, ‖h s x‖ ^ p) (Icc 0 T) := by
  let q := ENNReal.ofReal p
  let : Fact (1 ≤ q) := ⟨trace_exponent_one_le hp⟩
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨h₀p, hlim⟩ := largeHiggs_trace_mono_exponent hh htrace (trace_exponent_one_le hp)
    (ENNReal.ofReal_le_ofReal hpr)
  let u (s : ℝ) := if s ∈ Ioc 0 T then h s else h₀
  have hu (s : ℝ) : MemLp (u s) q volume := by
    by_cases hs : s ∈ Ioc 0 T
    · simpa only [u, ite_eq_left hs] using largeHiggs_slice_memLp hh hs q
    · simpa only [u, ite_eq_right hs] using h₀p
  have hLp : Tendsto (fun s => (hu s).toLp (u s)) (𝓝[Ioc 0 T] (0 : ℝ))
      (𝓝 (h₀p.toLp h₀)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u hu h₀ h₀p).2
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [u, ite_eq_left hs, q]
  have hpow := (hLp.norm).rpow_const (Or.inr hp₀.le)
  simp only [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp _)] at hpow
  have hright : ContinuousWithinAt (fun s => ∫ x, ‖h s x‖ ^ p) (Ioc 0 T) 0 := by
    rw [ContinuousWithinAt, hzero, trace_integral_eq_norm_rpow hp₀ h₀p]
    apply hpow.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [← trace_integral_eq_norm_rpow hp₀ (hu s)]
    simp only [u, ite_eq_left hs]
  intro s hs
  rcases hs.1.eq_or_lt with h | h
  · subst s
    rw [← Ioc_insert_left hT.le, continuousWithinAt_insert_self]
    exact hright
  · have hpCont := continuousOn_torus_integral_norm_rpow hp₀.le hh.continuousOn
    exact (hpCont s ⟨h, hs.2⟩).mono_of_mem_nhdsWithin <|
      mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, h, fun _ ht => ⟨ht.1, ht.2.2⟩⟩

end Trace

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem largeHiggs_evolution (S : YMHSetting n 𝔤 V) {r T : ℝ}
    {B C : ℝ → Torus2 → OneFormVal 𝔤} {h : ℝ → Torus2 → V} {h₀ : Torus2 → V}
    (hh : IsLargeHiggs S r T B C h₀ h) {s : ℝ} (hs : s ∈ Ioo 0 T) (x : Torus2) :
    HasDerivAt (fun t => h t x)
      (covLap (higgsAct S) (B s + C s) (h s) x +
        S.ρStar (-backgroundCovDivergence S (B s) (C s) x) (h s x) - ‖h s x‖ ^ 2 • h s x) s := by
  have hd := hh.1.2 s (by rwa [interior_Ioc]) x
  simpa only [deterministicHiggsOperator, higgsCube, map_neg, neg_apply,
    sub_eq_add_neg] using hd

private theorem continuousOn_largeHiggs_dissipation (S : YMHSetting n 𝔤 V) {T k : ℝ}
    {A : ℝ → Torus2 → OneFormVal 𝔤} {h : ℝ → Torus2 → V} (hk : 0 ≤ k)
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => A z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => h z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) :
    ContinuousOn (fun s => ∫ x, ‖h s x‖ ^ k *
      ∑ j : Fin 2, ‖covD (higgsAct S) (A s) j (h s) x‖ ^ 2) (Ioc 0 T) := by
  intro s hs
  let a := s / 2
  have ha : 0 < a := half_pos hs.1
  have has : a < s := half_lt_self hs.1
  have hsub : Icc a T ⊆ Ioc 0 T := fun _ ht => ⟨ha.trans_le ht.1, ht.2⟩
  have hAs := hA.mono (prod_mono hsub Subset.rfl)
  have hhs := hh.mono (prod_mono hsub Subset.rfl)
  have hfield := continuous_torusLift_slab (f := h) hhs.continuousOn
  have hgrad (j : Fin 2) : Continuous
      (fun z : Icc a T × Torus2 => covD (higgsAct S) (A z.1) j (h z.1) z.2) := by
    have hpart := contDiffOn_torusPartial_lift (f := h) (has.trans_le hs.2) (m := 0)
      (hhs.of_le (by simp)) j
    have hcomp := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).continuous.comp
      (continuous_torusLift_slab (f := A) hAs.continuousOn)
    exact (continuous_torusLift_slab (f := fun t => torusPartial j (h t)) hpart.continuousOn).add
      ((((higgsAct S).toContinuousBilinearMap.continuous).comp hcomp).clm_apply hfield)
  have hc := continuousOn_torus_integral (f := fun t x => ‖h t x‖ ^ k *
    ∑ j : Fin 2, ‖covD (higgsAct S) (A t) j (h t) x‖ ^ 2)
    ((hfield.norm.rpow_const (fun _ => Or.inr hk)).mul
      (continuous_finsetSum Finset.univ fun j _ => (hgrad j).norm.pow 2))
  exact (hc s ⟨has.le, hs.2⟩).mono_of_mem_nhdsWithin <|
    mem_nhdsWithin.2 ⟨Ioi a, isOpen_Ioi, has, fun _ ht => ⟨ht.1.le, ht.2.2⟩⟩

/-- Internal (L6994–7027). Pass the positive-slab norm drops to the strong initial trace. -/
theorem exists_largeHiggs_normDrops_of_lp_trace (S : YMHSetting n 𝔤 V)
    {p Λ γ : ℝ} (hp : 2 ≤ p) (hΛ : 0 < Λ) (hγ : 0 < γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {r T : ℝ}, max p 4 ≤ r → 0 < T →
      ∀ {B C : ℝ → Torus2 → OneFormVal 𝔤} {h : ℝ → Torus2 → V} {h₀ : Torus2 → V},
      (∀ A ∈ ({B, C} : Set (ℝ → Torus2 → OneFormVal 𝔤)),
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => A z.1 (torusProj z.2))
          (Ioc 0 T ×ˢ univ)) →
      IsLargeHiggs S r T B C h₀ h → h 0 = h₀ →
      let N := fun (q s : ℝ) => (eLpNorm (h s) (ENNReal.ofReal q) volume).toReal
      let diss := fun s => ∫ x, ‖h s x‖ ^ 2 *
        ∑ j : Fin 2, ‖covD (higgsAct S) (B s + C s) j (h s) x‖ ^ 2
      T * N p 0 ^ 2 ≤ Λ →
      (∀ t ∈ Icc 0 T, c * N p 0 ^ (γ + 2) * t ≤ N p 0 ^ γ - N p t ^ γ) ∧
      (4 ≤ γ → IntervalIntegrable diss volume 0 T ∧
        ∀ t ∈ Icc 0 T,
          γ * N 4 t ^ (γ - 4) * (∫ s in 0..t, diss s) ≤ N 4 0 ^ γ - N 4 t ^ γ) := by
  obtain ⟨c, hc, hdrop⟩ := higgsDetLarge_rpow_norm_drop S hp hΛ hγ
  refine ⟨c, hc, ?_⟩
  intro r T hr hT B C h h₀ hBC hh hzero
  dsimp only
  intro hsmall
  have hA := (hBC B (by simp)).add (hBC C (by simp))
  have hsub := prod_mono (Ioo_subset_Ioc_self : Ioo (0 : ℝ) T ⊆ Ioc 0 T)
    (Subset.rfl : (univ : Set (Fin 2 → ℝ)) ⊆ univ)
  have hu := hh.1.1.mono hsub
  have hAi := hA.mono hsub
  have heq := fun (s : ℝ) (hs : s ∈ Ioo 0 T) x => largeHiggs_evolution S hh hs x
  have hmem (q : ℝ) (hqr : q ≤ r) (t : ℝ) (ht : t ∈ Icc 0 T) :
      MemLp (h t) (ENNReal.ofReal q) volume := by
    rcases ht.1.eq_or_lt with h | hpos
    · subst t
      rw [hzero]
      exact hh.2.1.mono_exponent (ENNReal.ofReal_le_ofReal hqr)
    · exact largeHiggs_slice_memLp hh.1.1 ⟨hpos, ht.2⟩ _
  have hnorm (q : ℝ) (hq : 0 < q) (hqr : q ≤ r) (t : ℝ) (ht : t ∈ Icc 0 T) :=
    trace_norm_eq_integral hq (hmem q hqr t ht)
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  have hpr : p ≤ r := (le_max_left p 4).trans hr
  have h4r : 4 ≤ r := (le_max_right p 4).trans hr
  have hnormp := hnorm p (by linarith) hpr
  have hnorm4 := hnorm 4 (by norm_num) h4r
  constructor
  · intro t ht
    rw [hnormp 0 h0, hnormp t ht]
    rw [hnormp 0 h0] at hsmall
    exact hdrop T _ _ h hT.le hAi hu heq
      (largeHiggs_trace_integral_continuous (by linarith) hpr hT hh.1.1 hh.2 hzero)
      hsmall t ht
  · intro hγ4
    have hFc := largeHiggs_trace_integral_continuous (by norm_num : (1 : ℝ) ≤ 4) h4r hT
      hh.1.1 hh.2 hzero
    simp only [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast] at hFc
    have hGc := continuousOn_largeHiggs_dissipation S (A := fun s => B s + C s)
      (show (0 : ℝ) ≤ 2 by norm_num) hA hh.1.1
    simp only [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at hGc
    refine ⟨higgsDetLarge_intervalIntegrable_dissipation_four S hT.le hAi hu heq hFc hGc
      T (right_mem_Icc.mpr hT.le), ?_⟩
    intro t ht
    rw [hnorm4 0 h0, hnorm4 t ht]
    simp only [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
    exact higgsDetLarge_four_norm_drop S hγ4 hT.le hAi hu heq hFc hGc t ht

private theorem scalar_slab_subsolution_le_heat {a b : ℝ} (hab : a < b)
    {P : ℝ → Torus2 → ℝ}
    (hP : ContDiffOn ℝ 2 (fun z : ℝ × (Fin 2 → ℝ) => P z.1 (torusProj z.2))
      (Icc a b ×ˢ univ))
    (hsub : ∀ s ∈ Ioo a b, ∀ x, deriv (fun t => P t x) s - flatLap (P s) x ≤ 0)
    (x : Torus2) : P b x ≤ ∫ y, torusHeatKernel (b - a) (x - y) * P a y := by
  have hPa := contDiff_torus_slice_of_contDiffOn_lift hP (left_mem_Icc.mpr hab.le)
  let f : C(Torus2, ℝ) := ⟨P a, continuous_of_continuous_comp_torusProj hPa.continuous⟩
  let H (s : ℝ) : C(Torus2, ℝ) := flatHeatEvolution (Real.toNNReal s) f
  let Q (s : ℝ) (y : Torus2) := P (s + a) y - H s y
  have hH := (continuous_flatHeatEvolution f).comp continuous_real_toNNReal
  have hPshift : ContDiffOn ℝ 2 (fun z : ℝ × (Fin 2 → ℝ) => P (z.1 + a) (torusProj z.2))
      (Icc 0 (b - a) ×ˢ univ) :=
    hP.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn
      (fun _ hz => ⟨⟨le_add_of_nonneg_left hz.1.1, (le_sub_iff_add_le.mp hz.1.2)⟩, hz.2⟩)
  have hHjoint : Continuous (fun z : ℝ × (Fin 2 → ℝ) => H z.1 (torusProj z.2)) :=
    (hH.comp continuous_fst).eval (torusProj_isOpenQuotientMap.continuous.comp continuous_snd)
  have hQ := hPshift.continuousOn.sub hHjoint.continuousOn
  have hH₂ := (contDiffOn_flatHeatEvolution_positive f).of_le (m := 2) (by simp)
  have hsp (s : ℝ) (hs : s ∈ Ioo 0 (b - a)) : ContDiff ℝ 2 (Q s ∘ torusProj) :=
    (contDiff_torus_slice_of_contDiffOn_lift (f := fun t => P (t + a)) hPshift
      (Ioo_subset_Icc_self hs)).sub
      (contDiff_torus_slice_of_contDiffOn_lift (f := fun t y => H t y) hH₂ hs.1)
  have hd (s : ℝ) (hs : s ∈ Ioo 0 (b - a)) (y : Torus2) : HasDerivAt (fun t => Q t y)
      (deriv (fun t => P t y) (s + a) - flatLap (H s) y) s := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective y
    have hPs := hP.comp (contDiff_id.prodMk (contDiff_const (c := ξ))).contDiffOn
      (fun _ hz => ⟨hz, mem_univ ξ⟩ : MapsTo (fun t : ℝ => (t, ξ)) (Icc a b) (Icc a b ×ˢ univ))
    have hsa : s + a ∈ Ioo a b := ⟨lt_add_of_pos_left _ hs.1, lt_sub_iff_add_lt.mp hs.2⟩
    have hdP := ((hPs.differentiableOn (by norm_num) _ (Ioo_subset_Icc_self hsa)).differentiableAt
      (Icc_mem_nhds hsa.1 hsa.2)).hasDerivAt
    have hshift := hdP.scomp s ((hasDerivAt_id s).add_const a)
    change HasDerivAt ((fun t => P (t + a) (torusProj ξ)) - fun t => H t (torusProj ξ)) _ s
    simpa only [Function.comp_def, id_eq, smul_eq_mul, mul_one, one_mul] using
      hshift.sub (hasDerivAt_flatHeatEvolution_eq_flatLap hs.1 f hPa (torusProj ξ))
  have hineq (s : ℝ) (hs : s ∈ Ioo 0 (b - a)) (y : Torus2) :
      deriv (fun t => P t y) (s + a) - flatLap (H s) y - flatLap (Q s) y ≤
        (0 : ℝ) * Q s y + 0 := by
    have hsa : s + a ∈ Ioo a b := ⟨lt_add_of_pos_left _ hs.1, lt_sub_iff_add_lt.mp hs.2⟩
    have hLap := covLap_sub_of_contDiff (A := (0 : Torus2 → OneFormVal ℝ))
      (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) contDiff_const
      (contDiff_torus_slice_of_contDiffOn_lift hP (Ioo_subset_Icc_self hsa))
      (contDiff_torus_slice_of_contDiffOn_lift (f := fun t y => H t y) hH₂ hs.1)
    have hdiff : flatLap (Q s) y = flatLap (P (s + a)) y - flatLap (H s) y := by
      have hzero (j : Fin 2) (v : Torus2 → ℝ) :
          covD (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) (0 : Torus2 → OneFormVal ℝ) j v = torusPartial j v := by
        funext z
        simp [covD]
      change flatLap (P (s + a) - ⇑(H s)) y = _
      simpa only [Pi.sub_apply, covLap, hzero, flatLap] using congrFun hLap y
    rw [hdiff, zero_mul, add_zero]
    linarith [hsub (s + a) hsa y]
  have hbound (s : ℝ) (hs : s ∈ Ioo 0 (b - a)) : Q s x ≤ 0 := by
    simpa only [zero_mul, add_zero, mul_zero] using
      heatSubsolution_le_exp (c := 0) (d := 0) (M := 0) le_rfl le_rfl hQ hsp hd hineq
        (fun y => by simp [Q, H, f]) s ⟨hs.1.le, hs.2⟩ x
  have hcont : ContinuousOn (fun s => Q s x) (Icc 0 (b - a)) := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    exact hQ.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hs => ⟨hs, mem_univ ξ⟩)
  have hpos := sub_pos.mpr hab
  have hclosure := closure_Ioo hpos.ne
  have hlast : Q (b - a) x ≤ 0 :=
    le_on_closure hbound (hclosure.symm ▸ hcont) continuousOn_const
      (hclosure.symm ▸ right_mem_Icc.mpr hpos.le)
  have hcmp : P b x ≤ H (b - a) x := by
    simpa only [Q, sub_add_cancel, sub_nonpos] using hlast
  rw [show H (b - a) x = ∫ y, torusHeatKernel (b - a) (x - y) * P a y from by
    change (flatHeatEvolution (Real.toNNReal (b - a)) f) x = _
    rw [flatHeatEvolution_apply_pos_kernel_sub (by rwa [Real.coe_toNNReal _ hpos.le]),
      Real.coe_toNNReal _ hpos.le]
    rfl] at hcmp
  exact hcmp

private theorem largeHiggs_slab_norm_le_heat (S : YMHSetting n 𝔤 V) {r T a b : ℝ}
    {B C : ℝ → Torus2 → OneFormVal 𝔤} {h : ℝ → Torus2 → V} {h₀ : Torus2 → V}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => (B z.1 + C z.1) (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hh : IsLargeHiggs S r T B C h₀ h) (ha : 0 < a) (hab : a < b) (hb : b ≤ T) (x : Torus2) :
    ‖h b x‖ ≤ ∫ y, torusHeatKernel (b - a) (x - y) * ‖h a y‖ := by
  have hsub : Icc a b ⊆ Ioc 0 T := fun _ hs => ⟨ha.trans_le hs.1, hs.2.trans hb⟩
  have hH := hh.1.1.mono (prod_mono hsub Subset.rfl)
  let K (y : Torus2) := torusHeatKernel (b - a) (x - y)
  have hK : Continuous K :=
    (continuous_torusHeatKernel (sub_pos.mpr hab)).comp (continuous_const.sub continuous_id)
  have hha := continuous_of_continuous_comp_torusProj
    (contDiff_torus_slice_of_contDiffOn_lift hh.1.1 ⟨ha, hab.le.trans hb⟩).continuous
  have hlim := tendsto_integral_regularizedNorm_mul hha.aestronglyMeasurable
    (integrable_torus_of_continuous hK) (integrable_torus_of_continuous (hha.norm.mul hK))
  simp_rw [mul_comm _ (K _)] at hlim
  apply ge_of_tendsto (hlim.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  let P (s : ℝ) (y : Torus2) := regularizedNorm ε (h s y)
  have hP : ContDiffOn ℝ 2 (fun z : ℝ × (Fin 2 → ℝ) => P z.1 (torusProj z.2))
      (Icc a b ×ˢ univ) :=
    (((hH.of_le (m := 2) (by simp)).norm_sq ℝ).add contDiffOn_const).sqrt fun _ _ =>
      (add_pos_of_nonneg_of_pos (sq_nonneg _) hε).ne'
  refine (sub_nonneg.mp (regularizedNorm_error hε.le (h b x)).1).trans
    (scalar_slab_subsolution_le_heat hab hP (fun s hs y => ?_) x)
  have hsT : s ∈ Ioo 0 T := ⟨ha.trans hs.1, hs.2.trans_le hb⟩
  have hAs := contDiff_torus_slice_of_contDiffOn_lift (f := fun s => B s + C s)
    (hA.of_le (m := 1) (by simp)) (Ioo_subset_Ioc_self hsT)
  have hhs := contDiff_torus_slice_of_contDiffOn_lift (hH.of_le (m := 2) (by simp))
    (Ioo_subset_Icc_self hs)
  simpa only [P, regularizedNorm, Real.sqrt_eq_rpow] using
    higgsDetLarge_deriv_rpow_sub_flatLap_nonpos S (p := 1) le_rfl hε hAs hhs y
      (d := fun z => -backgroundCovDivergence S (B s) (C s) z) (largeHiggs_evolution S hh hsT y)

private theorem largeHiggs_norm_le_heat_of_trace (S : YMHSetting n 𝔤 V) {r T : ℝ}
    {B C : ℝ → Torus2 → OneFormVal 𝔤} {h : ℝ → Torus2 → V} {h₀ : Torus2 → V}
    (hr : 1 ≤ r) (hT₁ : T ≤ 1)
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => (B z.1 + C z.1) (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) (hh : IsLargeHiggs S r T B C h₀ h)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
    ‖h t x‖ ≤ ∫ y, torusHeatKernel t (x - y) * ‖h₀ y‖ := by
  obtain ⟨K, hK, hbound⟩ := exists_torusHeatKernel_le_div_of_le_one
  obtain ⟨h₀₁, htrace⟩ := largeHiggs_trace_mono_exponent hh.1.1 hh.2 le_rfl
    (trace_exponent_one_le hr)
  have h₀int := h₀₁.integrable le_rfl
  have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Ioo 0 (t / 2) := Ioo_mem_nhdsGT (half_pos ht.1)
  rw [nhdsWithin_Ioc_eq_nhdsGT (ht.1.trans_le ht.2)] at htrace
  let M := K / (t / 2)
  have hlag {a : ℝ} (ha : a ∈ Ioo 0 (t / 2)) : 0 < t - a := by linarith [ha.2, ht.1]
  have hrow (a : ℝ) (ha : a ∈ Ioo 0 (t / 2)) (y : Torus2) :
      ‖torusHeatKernel (t - a) (x - y)‖ ≤ M := by
    rw [Real.norm_of_nonneg (torusHeatKernel_pos (hlag ha) _).le]
    exact (hbound (hlag ha) (by linarith [ha.1, ht.2]) _).trans
      (div_le_div_of_nonneg_left (zero_le_one.trans hK) (half_pos ht.1) (by linarith [ha.2]))
  let J (a : ℝ) := ∫ y, torusHeatKernel (t - a) (x - y) * ‖h₀ y‖
  have hJ : Tendsto J (𝓝[>] (0 : ℝ)) (𝓝 (∫ y, torusHeatKernel t (x - y) * ‖h₀ y‖)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => M * ‖h₀ y‖)
    · filter_upwards [hev] with a ha
      exact ((continuous_torusHeatKernel (hlag ha)).comp (continuous_const.sub continuous_id))
        |>.aestronglyMeasurable.mul h₀int.norm.aestronglyMeasurable
    · filter_upwards [hev] with a ha
      exact Eventually.of_forall fun y => by
        rw [norm_mul, Real.norm_of_nonneg (norm_nonneg (h₀ y))]
        exact mul_le_mul_of_nonneg_right (hrow a ha y) (norm_nonneg _)
    · exact h₀int.norm.const_mul M
    · refine Eventually.of_forall fun y => ?_
      have hcont := continuous_torus_slab_of_continuousOn_lift
        (f := fun s z => torusHeatKernel s z) contDiffOn_torusHeatKernel_lift.continuousOn
      have hy : ContinuousOn (fun s => torusHeatKernel s (x - y)) (Ioi 0) := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact hcont.comp (continuous_id.prodMk continuous_const)
      have hyt := (hy t ht.1).continuousAt (Ioi_mem_nhds ht.1)
      have htlag : Tendsto (fun a : ℝ => t - a) (𝓝[>] 0) (𝓝 t) := by
        have hc : Continuous (fun a : ℝ => t - a) := continuous_const.sub continuous_id
        simpa only [sub_zero] using
          (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa only [Function.comp_def] using (hyt.tendsto.comp htlag).mul_const ‖h₀ y‖
  have herr : Tendsto (fun a => (eLpNorm (h a - h₀) 1 volume).toReal) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htrace
  have hsum := hJ.add (herr.const_mul M)
  apply ge_of_tendsto (by simpa only [mul_zero, add_zero] using hsum)
  filter_upwards [hev] with a ha
  have haT : a ∈ Ioc 0 T := ⟨ha.1, by linarith [ha.2, ht.1, ht.2]⟩
  have hmem := (largeHiggs_slice_memLp hh.1.1 haT (1 : ℝ≥0∞)).integrable le_rfl
  let k (y : Torus2) := torusHeatKernel (t - a) (x - y)
  have hk : Continuous k :=
    (continuous_torusHeatKernel (hlag ha)).comp (continuous_const.sub continuous_id)
  have hki {v : Torus2 → ℝ} (hv : Integrable v volume) : Integrable (fun y => k y * v y) volume :=
    hv.bdd_mul hk.aestronglyMeasurable (Eventually.of_forall (hrow a ha))
  have hd : (∫ y, ‖(h a - h₀) y‖) = (eLpNorm (h a - h₀) 1 volume).toReal := by
    rw [eLpNorm_one_eq_lintegral_enorm (hmem.sub h₀int).aestronglyMeasurable,
      integral_norm_eq_lintegral_enorm (hmem.sub h₀int).aestronglyMeasurable]
  calc
    ‖h t x‖ ≤ ∫ y, k y * ‖h a y‖ := largeHiggs_slab_norm_le_heat S hA hh ha.1
      (sub_pos.mp (hlag ha)) ht.2 x
    _ ≤ ∫ y, k y * ‖h₀ y‖ + M * ‖(h a - h₀) y‖ := by
      refine integral_mono (hki hmem.norm)
        ((hki h₀int.norm).add ((hmem.sub h₀int).norm.const_mul M)) (fun y => ?_)
      calc
        k y * ‖h a y‖ ≤ k y * (‖h₀ y‖ + ‖(h a - h₀) y‖) := by
          apply mul_le_mul_of_nonneg_left _ (torusHeatKernel_pos (hlag ha) _).le
          simpa only [Pi.sub_apply, add_sub_cancel] using norm_add_le (h₀ y) (h a y - h₀ y)
        _ ≤ _ := by
          rw [mul_add]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
            ((le_abs_self _).trans (hrow a ha y)) (norm_nonneg _))
    _ = J a + M * (eLpNorm (h a - h₀) 1 volume).toReal := by
      rw [integral_add (hki h₀int.norm) ((hmem.sub h₀int).norm.const_mul M), integral_const_mul, hd]

omit [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
private theorem eLpNorm_le_of_norm_le_heat {f g : Torus2 → V} {t : ℝ} (ht : 0 < t)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : MemLp f p volume) (hg : MemLp g p volume)
    (hbound : ∀ x, ‖f x‖ ≤ ∫ y, torusHeatKernel t (x - y) * ‖g y‖) :
    eLpNorm f p volume ≤ eLpNorm g p volume := by
  have hK : Continuous (fun z : Torus2 × Torus2 => torusHeatKernel t (z.1 - z.2)) :=
    (continuous_torusHeatKernel ht).comp (continuous_fst.sub continuous_snd)
  have hrow (x : Torus2) : ∫ y, torusHeatKernel t (x - y) = 1 := by
    rw [integral_sub_left_eq_self (torusHeatKernel t) volume x, integral_torusHeatKernel ht]
  have hcol (y : Torus2) : ∫ x, torusHeatKernel t (x - y) = 1 := by
    rw [integral_sub_right_eq_self (torusHeatKernel t) y, integral_torusHeatKernel ht]
  rcases eq_or_ne p ⊤ with rfl | hptop
  · rw [eLpNorm_exponent_top hf.aestronglyMeasurable, eLpNorm_exponent_top hg.aestronglyMeasurable]
    have hfin : eLpNormEssSup g volume ≠ ⊤ := by
      simpa only [eLpNorm_exponent_top hg.aestronglyMeasurable] using hg.eLpNorm_ne_top
    have hnorm : ∀ᵐ y ∂(volume : Measure Torus2), ‖g y‖ ≤ (eLpNormEssSup g volume).toReal := by
      filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := volume)] with y hy
      rw [← ofReal_norm] at hy
      exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hy
    refine eLpNormEssSup_le_of_ae_enorm_bound (Eventually.of_forall fun x => ?_)
    rw [← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal hfin]
    refine (hbound x).trans ?_
    calc
      _ ≤ ∫ y, torusHeatKernel t (x - y) * (eLpNormEssSup g volume).toReal := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun y => by positivity [
          (torusHeatKernel_pos ht (x - y)).le])
        · exact integrable_torus_of_continuous
            (((continuous_torusHeatKernel ht).comp (continuous_const.sub continuous_id)).mul
              continuous_const)
        · exact hnorm.mono fun y hy => mul_le_mul_of_nonneg_left hy (torusHeatKernel_pos ht _).le
      _ = _ := by rw [integral_mul_const, hrow x, one_mul]
  · have hq : 1 ≤ p.toReal := by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hptop hp
    have hq₀ := zero_lt_one.trans_le hq
    have hpq : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hptop
    have hfq : MemLp f (ENNReal.ofReal p.toReal) volume := by rwa [hpq]
    have hgq : MemLp g (ENNReal.ofReal p.toReal) volume := by rwa [hpq]
    have hgint : Integrable (fun y => ‖g y‖ ^ p.toReal) volume := hg.integrable_norm_rpow'
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
    have hKbound (x y : Torus2) := hM (x, y) (mem_univ _)
    let G (x y : Torus2) := torusHeatKernel t (x - y) * ‖g y‖ ^ p.toReal
    have hI : Integrable (Function.uncurry G) (volume.prod volume) :=
      (hgint.comp_snd volume).bdd_mul hK.aestronglyMeasurable
        (Eventually.of_forall fun z => hKbound z.1 z.2)
    have hj (x : Torus2) : ‖f x‖ ^ p.toReal ≤ ∫ y, G x y := by
      let k (y : Torus2) := torusHeatKernel t (x - y)
      have hk : Continuous k :=
        (continuous_torusHeatKernel ht).comp (continuous_const.sub continuous_id)
      let w (y : Torus2) := Real.toNNReal (k y)
      have hw : Measurable w := (continuous_real_toNNReal.comp hk).measurable
      have hwk (y : Torus2) : (w y : ℝ) = k y := Real.coe_toNNReal _ (torusHeatKernel_pos ht _).le
      let μ := (volume : Measure Torus2).withDensity (fun y => (w y : ℝ≥0∞))
      have hweight (v : Torus2 → ℝ) : ∫ y, v y ∂μ = ∫ y, k y * v y := by
        rw [integral_withDensity_eq_integral_smul hw]
        simp only [NNReal.smul_def, smul_eq_mul, hwk]
      have hwint {v : Torus2 → ℝ} (hv : Integrable v volume) : Integrable v μ := by
        apply (integrable_withDensity_iff_integrable_smul hw).2
        simpa only [NNReal.smul_def, smul_eq_mul, hwk] using
          hv.bdd_mul hk.aestronglyMeasurable (Eventually.of_forall (hKbound x))
      have hkn (y : Torus2) : 0 ≤ k y := (torusHeatKernel_pos ht _).le
      have : IsProbabilityMeasure μ := by
        constructor
        change (volume.withDensity (fun y => (w y : ℝ≥0∞))) univ = 1
        rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
        calc
          _ = ∫⁻ y, ‖k y‖ₑ := lintegral_congr fun y => by
            rw [← ofReal_norm, Real.norm_of_nonneg (hkn y)]
            rfl
          _ = ENNReal.ofReal (∫ y, ‖k y‖) :=
            (ofReal_integral_norm_eq_lintegral_enorm (integrable_torus_of_continuous hk)).symm
          _ = 1 := by
            simp only [Real.norm_of_nonneg (hkn _)]
            change ENNReal.ofReal (∫ y, torusHeatKernel t (x - y)) = 1
            rw [hrow x, ENNReal.ofReal_one]
      have hJ := (convexOn_rpow hq).map_integral_le
        (Real.continuous_rpow_const hq₀.le).continuousOn isClosed_Ici
        (Eventually.of_forall fun y => norm_nonneg (g y))
        (hwint (hg.integrable hp).norm) (hwint hgint)
      rw [hweight, hweight] at hJ
      exact (Real.rpow_le_rpow (norm_nonneg _) (hbound x) hq₀.le).trans hJ
    have hil : (∫ x, ‖f x‖ ^ p.toReal) ≤ ∫ y, ‖g y‖ ^ p.toReal := calc
      _ ≤ ∫ x, ∫ y, G x y := integral_mono_of_nonneg
        (Eventually.of_forall fun _ => by positivity) hI.integral_prod_left
        (Eventually.of_forall hj)
      _ = ∫ y, ∫ x, G x y := integral_integral_swap hI
      _ = _ := integral_congr_ae (Eventually.of_forall fun y => by
        dsimp only [G]
        rw [integral_mul_const, hcol y, one_mul])
    have hnorm : eLpNorm f (ENNReal.ofReal p.toReal) volume ≤
        eLpNorm g (ENNReal.ofReal p.toReal) volume := by
      rw [trace_eLpNorm_eq_integral hq₀ hfq, trace_eLpNorm_eq_integral hq₀ hgq]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity)
        hil (one_div_nonneg.mpr hq₀.le))
    simpa only [hpq] using hnorm

/-- Internal (L7033–7045). Transfer the scalar comparison and L² dissipation to the Lʳ trace. -/
theorem exists_largeHiggs_bounds_of_lp_trace (S : YMHSetting n 𝔤 V) {r : ℝ}
    (hr : 2 ≤ r) :
    ∃ K : ℝ, 0 < K ∧ ∀ {T : ℝ}, 0 < T → T ≤ 1 →
      ∀ {B C : ℝ → Torus2 → OneFormVal 𝔤} {h : ℝ → Torus2 → V} {h₀ : Torus2 → V},
      (∀ A ∈ ({B, C} : Set (ℝ → Torus2 → OneFormVal 𝔤)),
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => A z.1 (torusProj z.2))
          (Ioc 0 T ×ˢ univ)) →
      IsLargeHiggs S r T B C h₀ h →
      let diss := fun s => ∫ x, ∑ j : Fin 2, ‖covD (higgsAct S) (B s + C s) j (h s) x‖ ^ 2
      (∀ (p : ℝ≥0∞), 1 ≤ p → MemLp h₀ p volume →
        ∀ t ∈ Ioc 0 T, eLpNorm (h t) p volume ≤ eLpNorm h₀ p volume) ∧
      (∀ t ∈ Ioc 0 T, ∀ x, ENNReal.ofReal (t ^ (1 / r) * ‖h t x‖) ≤
        ENNReal.ofReal K * eLpNorm h₀ (ENNReal.ofReal r) volume) ∧
      IntervalIntegrable diss volume 0 T ∧
        (∫ s in 0..T, diss s) ≤ (eLpNorm h₀ 2 volume).toReal ^ 2 / 2 := by
  obtain ⟨K, hK, hsmooth⟩ := exists_integral_torusHeatKernel_smul_norm_le_rpow
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  refine ⟨K, hKpos, ?_⟩
  intro T hT hT₁ B C h h₀ hBC hh
  dsimp only
  have hr₁ : 1 ≤ r := by linarith
  have hr₀ : 0 < r := by linarith
  have hA : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => (B z.1 + C z.1) (torusProj z.2))
      (Ioc 0 T ×ˢ univ) := (hBC B (by simp)).add (hBC C (by simp))
  have hcmp := fun (t : ℝ) (ht : t ∈ Ioc 0 T) => largeHiggs_norm_le_heat_of_trace S hr₁ hT₁ hA hh ht
  refine ⟨?_, ?_, ?_⟩
  · intro p hp h₀p t ht
    exact eLpNorm_le_of_norm_le_heat ht.1 hp (largeHiggs_slice_memLp hh.1.1 ht p) h₀p (hcmp t ht)
  · intro t ht x
    have ht₁ := ht.2.trans hT₁
    have hle := (hcmp t ht x).trans (hsmooth hr₁ ht.1 ht₁ hh.2.1 x)
    have htpos : 0 < t ^ (1 / r) := Real.rpow_pos_of_pos ht.1 _
    rw [trace_eLpNorm_eq_integral hr₀ hh.2.1, ← ENNReal.ofReal_mul hKpos.le]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ t ^ (1 / r) * (K * t ^ (-(1 / r)) * (∫ y, ‖h₀ y‖ ^ r) ^ (1 / r)) :=
        mul_le_mul_of_nonneg_left hle htpos.le
      _ = _ := by rw [Real.rpow_neg ht.1.le]; field_simp
  · -- Only the value at zero is needed for the scalar energy curve.
    let u := Function.update h 0 h₀
    have huz : u 0 = h₀ := Function.update_self _ _ _
    have hue {s : ℝ} (hs : 0 < s) : u s = h s := Function.update_of_ne hs.ne' _ _
    have hu := hh.1.1.congr (fun z hz => congrFun (hue hz.1.1) _)
    have hut : HasLpInitialTrace r T u h₀ := by
      refine ⟨hh.2.1, hh.2.2.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [hue hs.1]
    have huSol : IsLargeHiggs S r T B C h₀ u := by
      refine ⟨⟨hu, ?_⟩, hut⟩
      intro s hs x
      have sp : 0 < s := (interior_subset hs : s ∈ Ioc 0 T).1
      rw [hue sp]
      refine (hh.1.2 s hs x).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds sp] with a ha
      exact congrFun (hue ha) x
    have hsub := prod_mono (Ioo_subset_Ioc_self : Ioo (0 : ℝ) T ⊆ Ioc 0 T)
      (Subset.rfl : (univ : Set (Fin 2 → ℝ)) ⊆ univ)
    have hAi := hA.mono hsub
    have hui := hu.mono hsub
    have heq := fun (s : ℝ) (hs : s ∈ Ioo 0 T) x => largeHiggs_evolution S huSol hs x
    have hFc := largeHiggs_trace_integral_continuous (by norm_num : (1 : ℝ) ≤ 2) hr hT hu hut huz
    simp only [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at hFc
    have hGc := continuousOn_largeHiggs_dissipation S (A := fun s => B s + C s) (k := 0)
      le_rfl hA hu
    simp only [Real.rpow_zero, one_mul] at hGc
    let G (s : ℝ) := ∫ x, ∑ j : Fin 2, ‖covD (higgsAct S) (B s + C s) j (h s) x‖ ^ 2
    let Gu (s : ℝ) := ∫ x, ∑ j : Fin 2, ‖covD (higgsAct S) (B s + C s) j (u s) x‖ ^ 2
    have hG : EqOn Gu G (Ioc 0 T) := fun s hs => by simp only [Gu, G, hue hs.1]
    have hI := higgsDetLarge_intervalIntegrable_dissipation_two S hT.le hAi hui heq hFc hGc
      T (right_mem_Icc.mpr hT.le)
    have hD := higgsDetLarge_integral_gradient_sq_le S hT.le hAi hui heq hFc hGc
      T (right_mem_Icc.mpr hT.le)
    have h₀₂ := hh.2.1.mono_exponent (ENNReal.ofReal_le_ofReal hr)
    have henergy := trace_integral_eq_norm_rpow (by norm_num : (0 : ℝ) < 2) h₀₂
    have htwo : ENNReal.ofReal 2 = 2 := by norm_num
    simp only [Real.rpow_two, htwo] at henergy
    refine ⟨(intervalIntegrable_congr (by rwa [uIoc_of_le hT.le])).mp hI, ?_⟩
    change (∫ s in 0..T, G s) ≤ _
    have hGint : (∫ s in 0..T, Gu s) = ∫ s in 0..T, G s :=
      intervalIntegral.integral_congr_Ioo_of_le hT.le (hG.mono Ioo_subset_Ioc_self)
    rw [← hGint]
    change (∫ s in 0..T, Gu s) ≤ _ at hD
    rw [huz, henergy] at hD
    linarith only [hD]

end YangMillsGlobal.Proofs

end
