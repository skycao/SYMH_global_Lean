/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Deterministic.System
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ROf

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.OpenPos
import YangMillsGlobal.Deterministic.DecreaseEnergy
import YangMillsGlobal.Deterministic.HiggsEvolution
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.PositiveTimeEvolution

/-! # Retention of the large Higgs norm drops

The total deterministic Higgs field retains three quarters of the quartic-exponent
and cubic norm drops in `Yang-Mills_Global.tex` L7413–7428 and L7481–7488.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem retention_norm_eq_integral {f : Torus2 → V} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    (eLpNorm f (ENNReal.ofReal p) volume).toReal = (∫ x, ‖f x‖ ^ p) ^ (1 / p) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by simp [hp]) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, one_div, ENNReal.toReal_ofReal]
  exact Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem retention_integral_eq_norm_pow {f : Torus2 → V} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    (∫ x, ‖f x‖ ^ p) = (eLpNorm f (ENNReal.ofReal p) volume).toReal ^ p := by
  rw [retention_norm_eq_integral hp hf, ← Real.rpow_mul (integral_nonneg fun _ => by positivity),
    one_div_mul_cancel hp.ne', Real.rpow_one]

omit [FiniteDimensional ℝ V] in
private theorem retention_trace_integral_continuous {r T p : ℝ} {h : ℝ → Torus2 → V}
    {h₀ : Torus2 → V} (hp : 1 ≤ p) (hpr : p ≤ r) (hT : 0 < T)
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => h z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) (htrace : HasLpInitialTrace r T h h₀) (hzero : h 0 = h₀) :
    ContinuousOn (fun s => ∫ x, ‖h s x‖ ^ p) (Icc 0 T) := by
  let q := ENNReal.ofReal p
  let qAtLeastOne : Fact (1 ≤ q) := ⟨by simpa [q] using ENNReal.ofReal_le_ofReal hp⟩
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hqr : q ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hpr
  have h₀p := htrace.1.mono_exponent hqr
  have hslice (s : ℝ) (hs : s ∈ Ioc 0 T) : MemLp (h s) q volume :=
    (continuous_of_continuous_comp_torusProj
      (contDiff_torus_slice_of_contDiffOn_lift hh hs).continuous).memLp_of_hasCompactSupport
        (.of_compactSpace _)
  let M := (volume (univ : Set Torus2)) ^ (1 / q.toReal - 1 / (ENNReal.ofReal r).toReal)
  have hM : M ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg
    (sub_nonneg.mpr (one_div_le_one_div_of_le
      (ENNReal.toReal_pos (by simp [q, hp₀]) ENNReal.ofReal_ne_top)
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hqr))) (measure_ne_top _ _)
  have hlim : Tendsto (fun s => eLpNorm (h s - h₀) q volume)
      (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
    have hbound : Tendsto (fun s => eLpNorm (h s - h₀) (ENNReal.ofReal r) volume * M)
        (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
      simpa only [zero_mul] using ENNReal.Tendsto.mul_const htrace.2 (Or.inr hM)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    · exact Eventually.of_forall fun _ => bot_le
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqr
        ((hslice s hs).sub h₀p).aestronglyMeasurable
  let u (s : ℝ) := if s ∈ Ioc 0 T then h s else h₀
  have hu (s : ℝ) : MemLp (u s) q volume := by
    by_cases hs : s ∈ Ioc 0 T
    · simpa only [u, ite_eq_left hs] using hslice s hs
    · simpa only [u, ite_eq_right hs] using h₀p
  have hLp : Tendsto (fun s => (hu s).toLp (u s)) (𝓝[Ioc 0 T] (0 : ℝ))
      (𝓝 (h₀p.toLp h₀)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u hu h₀ h₀p).2
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [u, ite_eq_left hs]
  have hpow := hLp.norm.rpow_const (Or.inr hp₀.le)
  simp only [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp _)] at hpow
  have hright : ContinuousWithinAt (fun s => ∫ x, ‖h s x‖ ^ p) (Ioc 0 T) 0 := by
    rw [ContinuousWithinAt, hzero, retention_integral_eq_norm_pow hp₀ h₀p]
    apply hpow.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [← retention_integral_eq_norm_pow hp₀ (hu s)]
    simp only [u, ite_eq_left hs]
  intro s hs
  rcases hs.1.eq_or_lt with h | h
  · subst s
    rw [← Ioc_insert_left hT.le, continuousWithinAt_insert_self]
    exact hright
  · have hcont := continuousOn_torus_integral_norm_rpow hp₀.le hh.continuousOn
    exact (hcont s ⟨h, hs.2⟩).mono_of_mem_nhdsWithin <|
      mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, h, fun _ ht => ⟨ht.1, ht.2.2⟩⟩

private theorem retention_update_zero (S : YMHSetting n 𝔤 V) {r T : ℝ}
    {B C : ℝ → Torus2 → OneFormVal 𝔤} {h : ℝ → Torus2 → V} {h₀ : Torus2 → V}
    (hh : IsLargeHiggs S r T B C h₀ h) :
    IsLargeHiggs S r T B C h₀ (Function.update h 0 h₀) := by
  have heq (s : ℝ) (hs : s ∈ Ioc 0 T) : Function.update h 0 h₀ s = h s :=
    Function.update_of_ne hs.1.ne' _ _
  refine ⟨⟨hh.1.1.congr fun z hz => congrFun (heq z.1 hz.1) _, ?_⟩, hh.2.1, ?_⟩
  · intro s hs x
    rw [heq s (interior_subset hs)]
    refine (hh.1.2 s hs x).congr_of_eventuallyEq ?_
    filter_upwards [mem_interior_iff_mem_nhds.mp hs] with t ht
    exact congrFun (heq t ht) x
  · refine hh.2.2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [heq s hs]

private theorem retention_trace_drop (S : YMHSetting n 𝔤 V) {p Λ γ : ℝ}
    (hp : 2 ≤ p) (hΛ : 0 < Λ) (hγ : 0 < γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {r T : ℝ}, p ≤ r → 0 < T →
      ∀ {B C : ℝ → Torus2 → OneFormVal 𝔤} {h : ℝ → Torus2 → V} {h₀ : Torus2 → V},
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z : ℝ × (Fin 2 → ℝ) => (B z.1 + C z.1) (torusProj z.2)) (Ioc 0 T ×ˢ univ) →
      IsLargeHiggs S r T B C h₀ h →
      T * (eLpNorm h₀ (ENNReal.ofReal p) volume).toReal ^ 2 ≤ Λ →
      ∀ t ∈ Ioc 0 T,
        c * (eLpNorm h₀ (ENNReal.ofReal p) volume).toReal ^ (γ + 2) * t ≤
          (eLpNorm h₀ (ENNReal.ofReal p) volume).toReal ^ γ -
            (eLpNorm (h t) (ENNReal.ofReal p) volume).toReal ^ γ := by
  obtain ⟨c, hc, hdrop⟩ := higgsDetLarge_rpow_norm_drop S hp hΛ hγ
  refine ⟨c, hc, ?_⟩
  intro r T hpr hT B C h h₀ hA hh hsmall t ht
  let u := Function.update h 0 h₀
  have hu := retention_update_zero S hh
  have hzero : u 0 = h₀ := Function.update_self _ _ _
  have hp₀ : 0 < p := by linarith
  have hsub := prod_mono (Ioo_subset_Ioc_self : Ioo (0 : ℝ) T ⊆ Ioc 0 T)
    (Subset.rfl : (univ : Set (Fin 2 → ℝ)) ⊆ univ)
  have hevol (s : ℝ) (hs : s ∈ Ioo 0 T) (x : Torus2) : HasDerivAt (fun v => u v x)
      (covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B s + C s) (u s) x +
        S.ρStar (-backgroundCovDivergence S (B s) (C s) x) (u s x) -
        ‖u s x‖ ^ 2 • u s x) s := by
    have hd := hu.1.2 s (by rwa [interior_Ioc]) x
    simpa only [deterministicHiggsOperator, higgsCube, map_neg, neg_apply, sub_eq_add_neg]
      using hd
  have hcont := retention_trace_integral_continuous (by linarith : 1 ≤ p) hpr hT
    hu.1.1 hu.2 hzero
  have h₀p := hh.2.1.mono_exponent (ENNReal.ofReal_le_ofReal hpr)
  have htp : MemLp (h t) (ENNReal.ofReal p) volume :=
    (continuous_of_continuous_comp_torusProj
      (contDiff_torus_slice_of_contDiffOn_lift hh.1.1 ht).continuous).memLp_of_hasCompactSupport
        (.of_compactSpace _)
  have ht_eq : u t = h t := Function.update_of_ne ht.1.ne' _ _
  rw [retention_norm_eq_integral hp₀ h₀p] at hsmall
  have hbudget : T * ((∫ x, ‖u 0 x‖ ^ p) ^ (1 / p)) ^ 2 ≤ Λ := by rwa [hzero]
  have h := hdrop T (B + C) (fun s x => -backgroundCovDivergence S (B s) (C s) x) u hT.le
    (hA.mono hsub) (hu.1.1.mono hsub) hevol hcont hbudget t (Ioc_subset_Icc_self ht)
  rw [hzero, ht_eq, ← retention_norm_eq_integral hp₀ h₀p,
    ← retention_norm_eq_integral hp₀ htp] at h
  exact h

private theorem retention_time_lp_budget (S : YMHSetting n 𝔤 V)
    {C₀ κ r T p : ℝ} (hC₀ : 0 ≤ C₀) (hT : 0 < T) (hT₁ : T ≤ 1)
    (hp : 2 ≤ p) (hpr : p ≤ r) {B : ℝ → Torus2 → OneFormVal 𝔤} {h₀ : Torus2 → V}
    {Hrough₀ : TestDual V} (hMem : MemLp h₀ (ENNReal.ofReal r) volume)
    (hsmall : deterministicSmallness S C₀ κ r T B h₀ Hrough₀ ≤ ENNReal.ofReal 1) :
    T * (eLpNorm h₀ (ENNReal.ofReal p) volume).toReal ^ 2 ≤ (2 * Real.pi) ^ 2 := by
  let N (q : ℝ) := (eLpNorm h₀ (ENNReal.ofReal q) volume).toReal
  let Λ := (2 * Real.pi) ^ 2
  have hΛ : 1 ≤ Λ := by dsimp [Λ]; nlinarith [Real.pi_gt_three]
  have hp₀ : 0 < p := by linarith
  have hr₀ := hp₀.trans_le hpr
  have hLoss : 1 ≤ gronwallPertLoss S C₀ T B 10 :=
    (one_le_gronwallFactor hC₀ (fun s => curvature S (B s)) 0 T).trans
      (gronwallFactor_le_gronwallPertLoss S C₀ T B 10)
  have hweighted : ENNReal.ofReal (T ^ (1 / 2 - 1 / r)) *
      eLpNorm h₀ (ENNReal.ofReal r) volume ≤ 1 := by
    rw [ENNReal.ofReal_one] at hsmall
    exact (le_self_add.trans (le_mul_of_one_le_left zero_le hLoss)).trans hsmall
  have hsmallR := ENNReal.toReal_mono ENNReal.one_ne_top hweighted
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hT.le _),
    ENNReal.toReal_one] at hsmallR
  have hfactor : T = T ^ (2 / r) * (T ^ (1 / 2 - 1 / r)) ^ 2 := by
    rw [← Real.rpow_mul_natCast hT.le, ← Real.rpow_add hT]
    rw [show 2 / r + (1 / 2 - 1 / r) * (2 : ℕ) = 1 by push_cast; ring, Real.rpow_one]
  have htime : T * N r ^ 2 ≤ 1 := by
    have hsquare : (T ^ (1 / 2 - 1 / r) * N r) ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (by positivity) hsmallR 2
    have htimepow : T ^ (2 / r) ≤ 1 := Real.rpow_le_one hT.le hT₁ (by positivity)
    calc
      _ = T ^ (2 / r) * (T ^ (1 / 2 - 1 / r) * N r) ^ 2 := by
        rw [mul_pow, ← mul_assoc, ← hfactor]
      _ ≤ T ^ (2 / r) * 1 := mul_le_mul_of_nonneg_left hsquare (by positivity)
      _ ≤ 1 := by simpa only [mul_one] using htimepow
  let α := 1 / p - 1 / r
  have hLp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal hpr)
    hMem.aestronglyMeasurable
  rw [ENNReal.toReal_ofReal hp₀.le, ENNReal.toReal_ofReal hr₀.le, torus_volume_univ,
    ENNReal.ofReal_rpow_of_pos (zero_lt_one.trans_le hΛ)] at hLp
  have hLpR : N p ≤ N r * Λ ^ α := by
    have hle := ENNReal.toReal_mono
      (ENNReal.mul_ne_top hMem.eLpNorm_ne_top ENNReal.ofReal_ne_top) hLp
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity) _)] at hle
  have hα₁ : α * (2 : ℕ) ≤ 1 := by
    have hpInv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp
    dsimp only [α]
    linarith [one_div_nonneg.mpr hr₀.le]
  change T * N p ^ 2 ≤ Λ
  calc
    _ ≤ T * (N r * Λ ^ α) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hLpR 2) hT.le
    _ = (T * N r ^ 2) * Λ ^ (α * (2 : ℕ)) := by
      rw [mul_pow, ← mul_assoc, Real.rpow_mul_natCast (by positivity)]
    _ ≤ Λ := by
      simpa only [one_mul, Real.rpow_one] using
        mul_le_mul htime (Real.rpow_le_rpow_of_exponent_le hΛ hα₁)
          (Real.rpow_nonneg (by positivity) _) zero_le_one

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem retention_pointwise_le_mixed_top {T : ℝ} (hT : 0 < T)
    {f : ℝ → Torus2 → V} (hf : Continuous (fun z : Ioc 0 T × Torus2 => f z.1 z.2))
    (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
    ‖f t x‖ₑ ≤ eLpNorm (fun s => eLpNorm (f s) ⊤ volume) ⊤
      (volume.restrict (Ioc 0 T)) := by
  let inner := fun s => eLpNorm (f s) ⊤ volume
  let bound := eLpNormEssSup inner (volume.restrict (Ioc 0 T))
  have hspace (s : ℝ) (hs : s ∈ Ioc 0 T) : ‖f s x‖ₑ ≤ inner s := by
    have hc : Continuous (f s) :=
      hf.comp ((continuous_const (y := (⟨s, hs⟩ : Ioc 0 T))).prodMk continuous_id)
    let c := eLpNormEssSup (f s) volume
    have heq : (fun y => min ‖f s y‖ₑ c) =ᵐ[volume] (fun y => ‖f s y‖ₑ) :=
      (ae_le_eLpNormEssSup (f := f s)).mono fun _ hy => min_eq_left hy
    have hn := continuous_enorm.comp hc
    exact (min_eq_left_iff.mp (congrFun
      ((Continuous.ae_eq_iff_eq volume (hn.min continuous_const) hn).mp heq) x)).trans
        eLpNormEssSup_le_eLpNorm_top
  have hc : ContinuousOn (fun s => ‖f s x‖ₑ) (Ioc 0 T) :=
    continuousOn_iff_continuous_domRestrict.mpr
      (continuous_enorm.comp (hf.comp (continuous_id.prodMk continuous_const)))
  have heq : (fun s => min ‖f s x‖ₑ bound) =ᵐ[volume.restrict (Ioc 0 T)]
      (fun s => ‖f s x‖ₑ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_le_eLpNormEssSup (f := inner)]
      with s hs hb
    rw [enorm_eq_self] at hb
    exact min_eq_left ((hspace s hs).trans hb)
  have hd : Ioc (0 : ℝ) T ⊆ closure (interior (Ioc 0 T)) := by
    rw [interior_Ioc, closure_Ioo hT.ne]
    exact Ioc_subset_Icc_self
  exact (min_eq_left_iff.mp (Measure.eqOn_of_ae_eq heq (hc.inf continuousOn_const) hc hd ht)).trans
    eLpNormEssSup_le_eLpNorm_top

private theorem retention_weighted_envelope (S : YMHSetting n 𝔤 V) {T b K : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → V}
    (hT : 0 < T) (hK : 0 ≤ K)
    (hu : Continuous (fun z : Ioc 0 T × Torus2 => u z.1 z.2))
    (hbound : weightedDerivativeMixedNorm (higgsAct S) B T ⊤ ⊤ (fun s => s ^ b) u 0 ≤
      ENNReal.ofReal K) (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
    ‖u t x‖ ≤ K * t ^ (-b) := by
  simp only [weightedDerivativeMixedNorm, covariantDerivativeWords, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, weightedWordMixedNorm, covariantDerivativeWord] at hbound
  have hf : Continuous (fun z : Ioc 0 T × Torus2 => (z.1 : ℝ) ^ b • u z.1 z.2) :=
    ((continuous_subtype_val.comp continuous_fst).rpow_const
      (fun z : Ioc 0 T × Torus2 => Or.inl z.1.2.1.ne')).smul hu
  have hw := Real.rpow_pos_of_pos ht.1 b
  have hle := (retention_pointwise_le_mixed_top hT hf t ht x).trans hbound
  rw [← ofReal_norm, norm_smul, Real.norm_of_nonneg hw.le, ENNReal.ofReal_le_ofReal_iff hK] at hle
  rw [Real.rpow_neg ht.1.le, ← div_eq_mul_inv, le_div_iff₀ hw]
  simpa only [mul_comm] using hle

omit [FiniteDimensional ℝ V] in
private theorem retention_cross_le {h f : Torus2 → V} (hh : Continuous h) (hf : Continuous f)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ x, ‖f x‖ ≤ M) :
    |∫ x, ‖h x‖ ^ 2 * inner ℝ (h x) (f x)| ≤
      (((2 * Real.pi) ^ 2) ^ (1 / 3 - 1 / 4 : ℝ)) ^ 3 *
        (eLpNorm h 4 volume).toReal ^ 3 * M := by
  have hcont : Continuous (fun x => ‖h x‖ ^ 2 * inner ℝ (h x) (f x)) :=
    (hh.norm.pow 2).mul (hh.inner hf)
  have hp : MemLp h (ENNReal.ofReal 4) volume := hh.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hholder := torus_integral_rpow_rpow_le hh.norm (fun x => norm_nonneg (h x))
    (p := 3) (q := 4) (by norm_num) (by norm_num)
  rw [← retention_norm_eq_integral (by norm_num : (0 : ℝ) < 4) hp] at hholder
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)
    hholder 3
  rw [← Real.rpow_mul_natCast (integral_nonneg fun _ => by positivity),
    show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one, mul_pow] at hpow
  have h3 : (∫ x, ‖h x‖ ^ (3 : ℕ)) ≤
      (((2 * Real.pi) ^ 2) ^ (1 / 3 - 1 / 4 : ℝ)) ^ 3 * (eLpNorm h 4 volume).toReal ^ 3 := by
    simpa only [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast, ENNReal.ofReal_ofNat]
      using hpow
  calc
    _ ≤ ∫ x, |‖h x‖ ^ 2 * inner ℝ (h x) (f x)| := abs_integral_le_integral_abs
    _ ≤ ∫ x, ‖h x‖ ^ 3 * M := by
      refine integral_mono (integrable_torus_of_continuous hcont.abs)
        (integrable_torus_of_continuous ((hh.norm.pow 3).mul continuous_const)) fun x => ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg _),
        show ‖h x‖ ^ 3 * M = ‖h x‖ ^ 2 * (‖h x‖ * M) by ring]
      exact mul_le_mul_of_nonneg_left
        ((abs_real_inner_le_norm (h x) (f x)).trans
          (mul_le_mul_of_nonneg_left (hbound x) (norm_nonneg _)))
        (sq_nonneg _)
    _ ≤ _ := by rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right h3 hM

omit [FiniteDimensional ℝ V] in
private theorem retention_spatial_inputs {r γ κ a Kenv : ℝ} (hr : 1 ≤ r) (hγ : 4 ≤ γ)
    (hκ : 0 ≤ κ) (ha : 0 ≤ a) (hKenv : 0 ≤ Kenv) :
    ∃ J : ℝ, 1 ≤ J ∧ ∀ (t : ℝ) (h L ρ : Torus2 → V), 0 < t → t ≤ 1 →
      Continuous h → Continuous L → Continuous ρ →
      (∀ x, ‖L x‖ ≤ t ^ (-(κ / 2 + 2 * a))) →
      (∀ x, ‖ρ x‖ ≤ Kenv * t ^ (γ - 4)) →
      let N := fun (p : ℝ≥0∞) (u : Torus2 → V) => (eLpNorm u p volume).toReal
      let X := N 4 h
      let P := ∫ x, ‖h x‖ ^ 2 * inner ℝ (h x) (L x)
      let Q := ∫ x, ‖h x‖ ^ 2 * inner ℝ (h x) (ρ x)
      N 4 (h + (L + ρ)) ≤ X + J * t ^ (-(κ / 2 + 2 * a)) ∧
      N (ENNReal.ofReal r) (h + (L + ρ)) ≤
        N (ENNReal.ofReal r) h + J * t ^ (-(κ / 2 + 2 * a)) ∧
      (N 4 (h + (L + ρ))) ^ 4 ≤
        X ^ 4 + 4 * P + 4 * Q + J * (1 + X ^ 2) * t ^ (-(8 * a + 2 * κ)) ∧
      |P| ≤ J * X ^ 3 * t ^ (-(κ / 2 + 2 * a)) ∧
      |Q| ≤ J * X ^ 3 * t ^ (γ - 4) := by
  let Λ := (2 * Real.pi) ^ 2
  let Z := 1 + Kenv
  let M (p : ℝ) := Λ ^ (1 / p)
  let D := (Λ ^ (1 / 3 - 1 / 4 : ℝ)) ^ 3
  let A₂ := 8 * Z ^ 2 * (2 * Real.pi)
  let A₄ := 3 * Z ^ 4 * Λ
  let J := 1 + Z * M 4 + Z * M r + D * Z + A₂ + A₄
  have hZ₁ : 1 ≤ Z := by dsimp [Z]; linarith
  have hZ : 0 ≤ Z := zero_le_one.trans hZ₁
  have hM (p : ℝ) : 0 ≤ M p := by dsimp [M, Λ]; positivity
  have hD : 0 ≤ D := by dsimp [D, Λ]; positivity
  have hA₂ : 0 ≤ A₂ := by dsimp [A₂]; positivity
  have hA₄ : 0 ≤ A₄ := by dsimp [A₄, Λ]; positivity
  have hterm₄ := mul_nonneg hZ (hM 4)
  have htermᵣ := mul_nonneg hZ (hM r)
  have htermD := mul_nonneg hD hZ
  have hJ₁ : 1 ≤ J := by dsimp only [J]; linarith
  have hJ₄ : Z * M 4 ≤ J := by dsimp only [J]; linarith
  have hJᵣ : Z * M r ≤ J := by dsimp only [J]; linarith
  have hJD : D * Z ≤ J := by dsimp only [J]; linarith
  have hJA₂ : A₂ ≤ J := by dsimp only [J]; linarith
  have hJA₄ : A₄ ≤ J := by dsimp only [J]; linarith
  refine ⟨J, hJ₁, ?_⟩
  intro t h L ρ ht ht₁ hh hL hρ hLbound hρbound N X P Q
  let e := κ / 2 + 2 * a
  let E := t ^ (-e)
  let W := t ^ (-(8 * a + 2 * κ))
  let R := Z * E
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hE : 0 ≤ E := Real.rpow_nonneg ht.le _
  have hW : 0 ≤ W := Real.rpow_nonneg ht.le _
  have hR (x : Torus2) : ‖L x + ρ x‖ ≤ R := by
    have htime : t ^ (γ - 4) ≤ E :=
      Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by linarith)
    calc
      _ ≤ ‖L x‖ + ‖ρ x‖ := norm_add_le _ _
      _ ≤ E + Kenv * E :=
        add_le_add (hLbound x) ((hρbound x).trans (mul_le_mul_of_nonneg_left htime hKenv))
      _ = R := by dsimp only [R, Z]; ring
  have hsum (p : ℝ) (hp : 1 ≤ p) (hJp : Z * M p ≤ J) :
      N (ENNReal.ofReal p) (h + (L + ρ)) ≤ N (ENNReal.ofReal p) h + J * E := by
    have hp₀ := zero_lt_one.trans_le hp
    have hnorm (f : Torus2 → V) (hf : Continuous f) :
        N (ENNReal.ofReal p) f = (∫ x, ‖f x‖ ^ p) ^ (1 / p) :=
      retention_norm_eq_integral hp₀ (hf.memLp_of_hasCompactSupport (.of_compactSpace _))
    have htri := integral_rpow_add_le hp hh (hL.add hρ) hR
    change (∫ x, ‖(h + (L + ρ)) x‖ ^ p) ^ (1 / p) ≤
      (∫ x, ‖h x‖ ^ p) ^ (1 / p) + R * M p at htri
    rw [← hnorm _ (hh.add (hL.add hρ)), ← hnorm _ hh] at htri
    have herror : R * M p ≤ J * E := by
      rw [show R * M p = (Z * M p) * E by dsimp only [R]; ring]
      exact mul_le_mul_of_nonneg_right hJp hE
    exact htri.trans (add_le_add_right herror _)
  refine ⟨?_, hsum r hr hJᵣ, ?_, ?_, ?_⟩
  · simpa only [ENNReal.ofReal_ofNat] using hsum 4 (by norm_num) hJ₄
  · have hfour (f : Torus2 → V) (hf : Continuous f) :
        (∫ x, ‖f x‖ ^ (4 : ℕ)) = (N 4 f) ^ 4 := by
      have hm : MemLp f (ENNReal.ofReal 4) volume :=
        hf.memLp_of_hasCompactSupport (.of_compactSpace _)
      have heq := retention_integral_eq_norm_pow (by norm_num : (0 : ℝ) < 4) hm
      rw [ENNReal.ofReal_ofNat] at heq
      simpa only [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast] using heq
    have hquartic := integral_norm_add_pow_four_le hh hL hρ hR
    change (∫ x, ‖(h + (L + ρ)) x‖ ^ (4 : ℕ)) ≤
      (∫ x, ‖h x‖ ^ (4 : ℕ)) + 4 * P + 4 * Q +
        8 * R ^ 2 * (2 * Real.pi) * Real.sqrt (∫ x, ‖h x‖ ^ (4 : ℕ)) +
        3 * R ^ 4 * Λ at hquartic
    rw [hfour _ (hh.add (hL.add hρ)), hfour _ hh] at hquartic
    change (N 4 (h + (L + ρ))) ^ 4 ≤
      X ^ 4 + 4 * P + 4 * Q + 8 * R ^ 2 * (2 * Real.pi) * Real.sqrt (X ^ 4) +
        3 * R ^ 4 * Λ at hquartic
    rw [show X ^ 4 = (X ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg X)] at hquartic
    have hR₂ : R ^ 2 ≤ Z ^ 2 * W := by
      dsimp only [R, E, W]
      rw [mul_pow, ← Real.rpow_mul_natCast ht.le]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply Real.rpow_le_rpow_of_exponent_ge ht ht₁
      push_cast
      dsimp only [e] at *
      linarith
    have hR₄ : R ^ 4 = Z ^ 4 * W := by
      dsimp only [R, E, W]
      rw [mul_pow, ← Real.rpow_mul_natCast ht.le]
      congr 2
      push_cast
      dsimp only [e]
      ring
    have hquadratic : 8 * R ^ 2 * (2 * Real.pi) * X ^ 2 ≤ J * X ^ 2 * W := calc
      _ ≤ 8 * (Z ^ 2 * W) * (2 * Real.pi) * X ^ 2 := by
        gcongr
      _ = A₂ * X ^ 2 * W := by dsimp only [A₂]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hJA₂ (sq_nonneg _)) hW
    have hfourth : 3 * R ^ 4 * Λ ≤ J * W := calc
      _ = A₄ * W := by rw [hR₄]; dsimp only [A₄]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hJA₄ hW
    change _ ≤ X ^ 4 + 4 * P + 4 * Q + J * (1 + X ^ 2) * W
    linarith only [hquartic, hquadratic, hfourth]
  · have hJ' : D * 1 ≤ J := (mul_le_mul_of_nonneg_left hZ₁ hD).trans hJD
    calc
      |P| ≤ D * X ^ 3 * E := retention_cross_le hh hL hE hLbound
      _ = (D * 1) * X ^ 3 * E := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hJ' (pow_nonneg ENNReal.toReal_nonneg _)) hE
  · let F := t ^ (γ - 4)
    have hF : 0 ≤ F := Real.rpow_nonneg ht.le _
    have hJ' : D * Kenv ≤ J :=
      (mul_le_mul_of_nonneg_left (by dsimp only [Z]; linarith) hD).trans hJD
    calc
      |Q| ≤ D * X ^ 3 * (Kenv * F) := retention_cross_le hh hρ (mul_nonneg hKenv hF) hρbound
      _ = (D * Kenv) * X ^ 3 * F := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hJ' (pow_nonneg ENNReal.toReal_nonneg _)) hF

private theorem retention_parameters {γ₁ a : ℝ} (hγ₄ : 4 < γ₁) (hγ₅ : γ₁ < 5)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 400) :
    ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      let κ := kappaOf ϰ
      let r := rOf ϰ
      0 ≤ κ ∧ 4 ≤ r ∧ γ₁ / 5 + κ ≤ 1 ∧ γ₁ * (κ / 2 + 2 * a) + κ ≤ 1 ∧
        5 * (κ / 2 + 2 * a) ≤ 1 ∧
        (2 * κ + 8 * a) * (γ₁ + 2) / 4 + κ ≤ (6 - γ₁) / 4 ∧
        κ ≤ (γ₁ - 4) * (γ₁ + 1) / 3 ∧ 5 / 3 * (κ / 2 + 2 * a) + κ ≤ 1 / 3 := by
  let ε := min (1 / 400 : ℝ) (min ((5 - γ₁) / 5) ((γ₁ - 4) * (γ₁ + 1) / 3))
  have hε : 0 < ε := by
    dsimp only [ε]
    exact lt_min (by norm_num) (lt_min (by linarith)
      (div_pos (mul_pos (sub_pos.mpr hγ₄) (by linarith)) (by norm_num)))
  have hϰnear : ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), ϰ ∈ Ioc 0 ε := Ioc_mem_nhdsGT hε
  filter_upwards [hϰnear] with ϰ hϰ
  intro κ r
  have hϰ₀ : 0 < ϰ := hϰ.1
  have hϰ₁ : ϰ ≤ 1 / 400 := hϰ.2.trans (min_le_left _ _)
  have hϰle : ϰ ≤ 1 := hϰ₁.trans (by norm_num)
  have hpow (m : ℕ) : ϰ ^ m.succ ≤ ϰ := by
    rw [pow_succ]
    exact mul_le_of_le_one_left hϰ₀.le (pow_le_one₀ hϰ₀.le hϰle)
  have hκ₀ : 0 ≤ κ := by change 0 ≤ ϰ ^ (64 : ℕ); positivity
  have hκϰ : κ ≤ ϰ := hpow 63
  have hκ₁ : κ ≤ 1 / 400 := hκϰ.trans hϰ₁
  have hκmin : κ ≤ min ((5 - γ₁) / 5) ((γ₁ - 4) * (γ₁ + 1) / 3) :=
    hκϰ.trans (hϰ.2.trans (min_le_right _ _))
  have hA : γ₁ / 5 + κ ≤ 1 := by linarith [hκmin.trans (min_le_left _ _)]
  have hE : κ ≤ (γ₁ - 4) * (γ₁ + 1) / 3 := hκmin.trans (min_le_right _ _)
  have he₀ : 0 ≤ κ / 2 + 2 * a := by positivity
  have he₁ : κ / 2 + 2 * a ≤ 1 / 160 := by linarith
  have hB : γ₁ * (κ / 2 + 2 * a) + κ ≤ 1 := by
    have h := mul_le_mul hγ₅.le he₁ he₀ (by norm_num : (0 : ℝ) ≤ 5)
    linarith
  have hC : 5 * (κ / 2 + 2 * a) ≤ 1 := by linarith
  have hD : (2 * κ + 8 * a) * (γ₁ + 2) / 4 + κ ≤ (6 - γ₁) / 4 := by
    have h := mul_le_mul (show 2 * κ + 8 * a ≤ 1 / 40 by linarith)
      (show γ₁ + 2 ≤ 7 by linarith) (show 0 ≤ γ₁ + 2 by positivity) (by norm_num)
    linarith
  have hsmallCube : 5 / 3 * (κ / 2 + 2 * a) + κ ≤ 1 / 3 := by linarith
  have hr : 4 ≤ r := by
    change 4 ≤ ϰ ^ (-128 : ℤ)
    rw [show (-128 : ℤ) = -(128 : ℤ) by rfl, zpow_neg]
    change (4 : ℝ) ≤ (ϰ ^ (128 : ℕ))⁻¹
    rw [le_inv_comm₀ (by norm_num) (pow_pos hϰ₀ _)]
    exact (hpow 127).trans (hϰ₁.trans (by norm_num))
  exact ⟨hκ₀, hr, hA, hB, hC, hD, hE, hsmallCube⟩

/-- Internal (S7). `le:iteration_deterministic_bounds_mid2` (L7413–7428) and
`le:iteration_deterministic_bounds_mid3` (L7481–7488), with γ₂ = 3. -/
theorem deterministicHiggs_retains_norm_drop_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₁ : ℝ in 𝓝[>] (4 : ℝ),
    ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      let κ := kappaOf ϰ
      let r := rOf ϰ
      ∃ c₁ ∈ Ioc (0 : ℝ) 1,
        ∀ Kenv : ℝ, 0 ≤ Kenv → ∃ K : ℝ, 0 < K ∧
          ∀ {T : ℝ}, 0 < T → T ≤ 1 →
          ∀ {B₀ : TestDual (OneFormVal 𝔤)} {B C : ℝ → Torus2 → OneFormVal 𝔤}
            {H L h : ℝ → Torus2 → V} {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V},
            IsDeterministicBackground S κ T B₀ B → IsDeterministicSystemSol S T B C H H₀ →
            IsHiggsDataSplit r H₀ h₀ Hrough₀ → IsLargeHiggs S r T B C h₀ h →
            IsCovHeatPropagation (higgsAct S) κ T B Hrough₀ L →
            deterministicSmallness S C₀ κ r T B h₀ Hrough₀ ≤ ENNReal.ofReal c₁ →
            weightedDerivativeMixedNorm (higgsAct S) B T ⊤ ⊤
              (fun s => s ^ (κ / 2 + 2 * a)) L 0 ≤ 1 →
            weightedDerivativeMixedNorm (higgsAct S) B T ⊤ ⊤
              (fun s => s ^ (-(γ₁ - 4))) (H - L - h) 0 ≤ ENNReal.ofReal Kenv →
            ∀ t ∈ Ioc 0 T,
              let N := fun (p : ℝ≥0∞) (u : Torus2 → V) => (eLpNorm u p volume).toReal
              let Q := (N 4 h₀) ^ γ₁
              let R := (N (ENNReal.ofReal r) h₀) ^ (3 : ℝ)
              let cross := ∫ x : Torus2, ‖h t x‖ ^ 2 * inner ℝ (h t x) (L t x)
              (N 4 (H t)) ^ γ₁ ≤ Q - (3 / 4 : ℝ) * (Q - (N 4 (h t)) ^ γ₁) +
                K * t ^ (-1 + κ) + K * (N 4 h₀) ^ (γ₁ - 4) * |cross| ∧
              (N (ENNReal.ofReal r) (H t)) ^ (3 : ℝ) ≤
                R - (3 / 4 : ℝ) * (R - (N (ENNReal.ofReal r) (h t)) ^ (3 : ℝ)) +
                  K * t ^ (-1 + κ) := by
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with C₀ hC₀
  have hγnear : ∀ᶠ γ : ℝ in 𝓝[>] (4 : ℝ), γ ∈ Ioc 4 (9 / 2) :=
    Ioc_mem_nhdsGT (by norm_num)
  filter_upwards [hγnear] with γ₁ hγ
  have hγ₄ : 4 < γ₁ := hγ.1
  have hγ₅ : γ₁ < 5 := hγ.2.trans_lt (by norm_num)
  have hγ₀ : 0 < γ₁ := (by norm_num : (0 : ℝ) < 4).trans hγ₄
  have hanear : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), a ∈ Ioc 0 (1 / 400) :=
    Ioc_mem_nhdsGT (by norm_num)
  filter_upwards [hanear] with a ha
  have ha₀ : 0 ≤ a := ha.1.le
  have ha₁ : a ≤ 1 / 400 := ha.2
  filter_upwards [retention_parameters hγ₄ hγ₅ ha₀ ha₁] with ϰ hparams
  intro κ r
  obtain ⟨hκ₀, hr, hA, hB, hC, hD, hE, hsmallCube⟩ := hparams
  have hr₂ : 2 ≤ r := (by norm_num : (2 : ℝ) ≤ 4).trans hr
  have hΛ : 0 < (2 * Real.pi) ^ 2 := by positivity
  obtain ⟨c₄, hc₄, hdrop₄⟩ := retention_trace_drop S (p := 4) (by norm_num) hΛ hγ₀
  obtain ⟨cᵣ, hcᵣ, hdropᵣ⟩ := retention_trace_drop S hr₂ hΛ (by norm_num : (0 : ℝ) < 3)
  refine ⟨1, ⟨zero_lt_one, le_rfl⟩, ?_⟩
  intro Kenv hKenv
  obtain ⟨J, hJ, hspace⟩ :=
    retention_spatial_inputs (V := V) (one_le_two.trans hr₂) hγ₄.le hκ₀ ha₀ hKenv
  obtain ⟨C₄, hC₄, hfour⟩ :=
    retention_four_core hγ₄ hγ₅ hκ₀ ha₀ hc₄ hJ hA hB hC hD hE
  obtain ⟨Cᵣ, hCᵣ, hcube⟩ := retention_cube_core hκ₀ ha₀ hcᵣ hJ hsmallCube
  let K := 1 + C₄ + Cᵣ
  have hK₄ : C₄ ≤ K := by dsimp only [K]; linarith
  have hKᵣ : Cᵣ ≤ K := by dsimp only [K]; linarith
  refine ⟨K, by dsimp only [K]; positivity, ?_⟩
  intro T hT hT₁ B₀ B C H L h H₀ Hrough₀ h₀ hbg hsys _ hh hlin hsmall hLb hρb t ht
    N Q R cross
  have ht₁ := ht.2.trans hT₁
  have hBC : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => (B z.1 + C z.1) (torusProj z.2)) (Ioc 0 T ×ˢ univ) :=
    hbg.1.2.1.1.add hsys.2.1.1
  have hbudget (p : ℝ) (hp : 2 ≤ p) (hpr : p ≤ r) :=
    retention_time_lp_budget S hC₀ hT hT₁ hp hpr hh.2.1 hsmall
  have hd₄ : c₄ * N 4 h₀ ^ (γ₁ + 2) * t ≤ N 4 h₀ ^ γ₁ - N 4 (h t) ^ γ₁ := by
    simpa only [N, ENNReal.ofReal_ofNat] using
      hdrop₄ hr hT hBC hh (hbudget 4 (by norm_num) hr) t ht
  have hdᵣ := hdropᵣ le_rfl hT hBC hh (hbudget r hr₂ le_rfl) t ht
  have hN (p : ℝ≥0∞) (u : Torus2 → V) : 0 ≤ N p u := ENNReal.toReal_nonneg
  have hmono {p : ℝ≥0∞} {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
      (hd : c * N p h₀ ^ (δ + 2) * t ≤ N p h₀ ^ δ - N p (h t) ^ δ) :
      N p (h t) ≤ N p h₀ := by
    apply (Real.rpow_le_rpow_iff (hN _ _) (hN _ _) hδ).mp
    have hout : 0 ≤ c * N p h₀ ^ (δ + 2) * t :=
      mul_nonneg (mul_nonneg hc.le (Real.rpow_nonneg (hN _ _) _)) ht.1.le
    exact sub_nonneg.mp (hout.trans hd)
  have hHcont := continuous_torus_slab_of_continuousOn_lift hsys.2.2.1.1.continuousOn
  have hLcont := continuous_torus_slab_of_continuousOn_lift hlin.1.1.continuousOn
  have hhcont := continuous_torus_slab_of_continuousOn_lift hh.1.1.continuousOn
  let ρ := H - L - h
  have hρcont : Continuous (fun z : Ioc 0 T × Torus2 => ρ z.1 z.2) :=
    (hHcont.sub hLcont).sub hhcont
  have hslice {u : ℝ → Torus2 → V} (hu : Continuous (fun z : Ioc 0 T × Torus2 => u z.1 z.2)) :
      Continuous (u t) :=
    hu.comp ((continuous_const (y := (⟨t, ht⟩ : Ioc 0 T))).prodMk continuous_id)
  have hLpoint : ∀ x, ‖L t x‖ ≤ t ^ (-(κ / 2 + 2 * a)) := by
    intro x
    have hb := retention_weighted_envelope S (B := B) (b := κ / 2 + 2 * a) (K := 1)
      hT zero_le_one hLcont (by rwa [ENNReal.ofReal_one]) t ht x
    simpa only [one_mul] using hb
  have hρpoint : ∀ x, ‖ρ t x‖ ≤ Kenv * t ^ (γ₁ - 4) := by
    intro x
    simpa only [neg_neg] using retention_weighted_envelope S hT hKenv hρcont hρb t ht x
  have hsum : h t + (L t + ρ t) = H t := by
    ext x
    simp only [ρ, Pi.add_apply, Pi.sub_apply]
    abel
  have hinputs := hspace t (h t) (L t) (ρ t) ht.1 ht₁ (hslice hhcont) (hslice hLcont)
    (hslice hρcont) hLpoint hρpoint
  dsimp only at hinputs
  rw [hsum] at hinputs
  obtain ⟨hsum₄, hsumᵣ, hquartic, hcross, hrem⟩ := hinputs
  let E := J * t ^ (-(κ / 2 + 2 * a))
  have hE₀ : 0 ≤ E := mul_nonneg (zero_le_one.trans hJ) (Real.rpow_nonneg ht.1.le _)
  have hb₄ := hfour t (N 4 h₀) (N 4 (h t)) (N 4 (H t)) E cross
    (∫ x, ‖h t x‖ ^ 2 * inner ℝ (h t x) (ρ t x))
    ht.1 ht₁ (hN _ _) (hmono hc₄ hγ₀ hd₄) (hN _ _) hE₀ hsum₄ le_rfl
    hquartic hcross hrem (fun _ => hd₄)
  let p := ENNReal.ofReal r
  have hbᵣ := hcube t (N p h₀) (N p (h t)) E (N p (H t)) ht.1 ht₁
    (hN _ _) (hmono hcᵣ (by norm_num) hdᵣ) hE₀ le_rfl (hN _ _) hsumᵣ (fun _ => by
      have hd := hdᵣ
      rw [show (3 + 2 : ℝ) = (5 : ℝ) by norm_num] at hd
      simpa only [show (5 : ℝ) = (5 : ℕ) by norm_num, show (3 : ℝ) = (3 : ℕ) by norm_num,
        Real.rpow_natCast] using hd)
  have htime : 0 ≤ t ^ (-1 + κ) := Real.rpow_nonneg ht.1.le _
  constructor
  · calc
      _ ≤ _ := hb₄
      _ ≤ _ := by
        have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK₄
          (Real.rpow_nonneg (hN 4 h₀) (γ₁ - 4))) (abs_nonneg cross)
        exact add_le_add (add_le_add_right (mul_le_mul_of_nonneg_right hK₄ htime) _) hp
  · simp only [R, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    exact hbᵣ.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right hKᵣ htime) _)

end YangMillsGlobal.Proofs

end
