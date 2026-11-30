/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Deterministic.System
public import YangMillsGlobal.YMFlow.FlatHeat.TorusJet

import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.YMFlow.DeTurck.ClassicalMild
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel
import YangMillsGlobal.YMFlow.Gauge.ChartRestart
import YangMillsGlobal.YMFlow.Gauge.ChartSmoothBootstrap
import YangMillsGlobal.YMFlow.RoughBackgroundWeightedCovariantHessian
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Uniqueness and restarts for the deterministic system on positive slabs

Continuous first-jet paths, uniqueness from the left slice, and uniform classical
restarts on bounded first-jet balls for §5 of `Yang-Mills_Global.tex` (L6921).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal TensorProduct Topology

namespace YangMillsGlobal.Proofs

private noncomputable local instance slabJetNormedSpace (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : NormedSpace ℝ (torusC1Submodule E) :=
  instNormedSpaceTorusC1

/-- NEW (helper for G1). A field smooth on a closed positive slab is a continuous path in the
first-jet space. With `deterministicSystem_eqOn_of_eq_left` this gives positive-slab uniqueness
for two branches that are both smooth on [a, b]. -/
theorem exists_torusC1Path_of_contDiffOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {a b : ℝ} (hab : a < b) {u : ℝ → Torus2 → E}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Icc a b ×ˢ univ)) :
    ∃ J : ContinuousMap (Icc a b) (torusC1Submodule E), ∀ t : Icc a b, u t = (J t).1.1 := by
  let J (t : Icc a b) := torusFirstJet (u t) ((contDiff_torusLift_slice hu t.2).of_le (by simp))
  refine ⟨⟨J, ?_⟩, fun _ => rfl⟩
  apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
  refine (ContinuousMap.continuous_of_continuous_uncurry (fun t => (J t).1.1) ?_).prodMk
    (ContinuousMap.continuous_of_continuous_uncurry (fun t => (J t).1.2) ?_)
  · exact continuous_torusLift_slab hu.continuousOn
  · change Continuous (fun q : Icc a b × Torus2 => torusSpatialDerivative (u q.1) q.2)
    unfold torusSpatialDerivative
    refine continuous_finsetSum _ fun j _ => ?_
    exact ((ContinuousLinearMap.smulRightL ℝ (Fin 2 → ℝ) E) _).continuous.comp
      (continuous_torusLift_slab (f := fun t => torusPartial j (u t))
        (contDiffOn_torusPartial_lift hab (m := 0) (hu.of_le (by simp)) j).continuousOn)

section System

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private abbrev SystemValue (𝔤 V : Type*) [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] :=
  OneFormVal 𝔤 × V

private abbrev SpatialJet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E × ((Fin 2 → ℝ) →L[ℝ] E)

private noncomputable def systemSlabPolynomial
    (bracket : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤) (act : 𝔤 →L[ℝ] V →L[ℝ] V)
    (current : V →L[ℝ] V →L[ℝ] 𝔤) (metric : V →L[ℝ] V →L[ℝ] ℝ)
    (p : SpatialJet (OneFormVal 𝔤) × SpatialJet (SystemValue 𝔤 V)) : SystemValue 𝔤 V :=
  let proj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤)
  let B (i : Fin 2) := proj i p.1.1
  let C (i : Fin 2) := proj i p.2.1.1
  let H := p.2.1.2
  let dB (j i : Fin 2) := proj i (p.1.2 (Pi.single j 1))
  let dC (j i : Fin 2) := proj i (p.2.2 (Pi.single j 1)).1
  let dH (j : Fin 2) := (p.2.2 (Pi.single j 1)).2
  let F (i j : Fin 2) := dB i j - dB j i + bracket (B i) (B j)
  let D (j i : Fin 2) := dC j i + bracket (B j) (C i)
  let G (j : Fin 2) := dH j + act (B j) H
  (WithLp.toLp 2 (fun i : Fin 2 =>
    (∑ j : Fin 2, ((2 : ℝ) • bracket (B j) (dC j i) + bracket (dB j j) (C i) +
      bracket (B j) (bracket (B j) (C i)) + (2 : ℝ) • bracket (F i j) (C j) +
      (2 : ℝ) • bracket (C j) (D j i) - bracket (C j) (D i j) +
      bracket (C j) (bracket (C j) (C i)))) +
    current H (dH i + act (B i + C i) H)),
    (∑ j : Fin 2, ((2 : ℝ) • act (B j) (dH j) + act (dB j j) H +
      act (B j) (act (B j) H) + (2 : ℝ) • act (C j) (G j) +
      act (C j) (act (C j) H))) - metric H H • H)

private noncomputable def systemSlabForce (S : YMHSetting n 𝔤 V) :=
  systemSlabPolynomial S.bracket.toContinuousBilinearMap S.ρStar.toContinuousLinearMap
    ((TensorProduct.mk ℝ V V).compr₂ (bil S)).toContinuousBilinearMap (innerSL ℝ)

private theorem contDiff_systemSlabForce (S : YMHSetting n 𝔤 V) :
    ContDiff ℝ (⊤ : ℕ∞) (systemSlabForce S) := by
  unfold systemSlabForce
  generalize S.bracket.toContinuousBilinearMap = bracket
  generalize S.ρStar.toContinuousLinearMap = act
  generalize ((TensorProduct.mk ℝ V V).compr₂ (bil S)).toContinuousBilinearMap = current
  generalize (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) = metric
  apply ContDiff.prodMk
  · apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.contDiff.comp
    apply contDiff_pi.mpr
    intro i
    apply ContDiff.add
    · refine ContDiff.sum fun j _ => ?_
      fun_prop
    · fun_prop
  · apply ContDiff.sub
    · refine ContDiff.sum fun j _ => ?_
      fun_prop
    · fun_prop

end System

section FlatSlab

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [CompleteSpace E] in
private theorem continuous_slabDerivativeProd {X : Type*} [TopologicalSpace X]
    {f : X → (Fin 2 → ℝ) →L[ℝ] E} {g : X → (Fin 2 → ℝ) →L[ℝ] F}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => (f x).prod (g x)) :=
  (Continuous.prod_mapL ℝ hf hg).clm_comp (continuous_const (y :=
    (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)).prod (ContinuousLinearMap.id ℝ (Fin 2 → ℝ))))

private noncomputable def pairSlabJets (u : torusC1Submodule E) (v : torusC1Submodule F) :
    torusC1Submodule (E × F) :=
  ⟨(u.1.1.prodMk v.1.1, ⟨fun x => (u.1.2 x).prod (v.1.2 x),
    continuous_slabDerivativeProd u.1.2.continuous v.1.2.continuous⟩),
    fun y => (u.2 y).prodMk (v.2 y)⟩

omit [CompleteSpace E] in
private theorem continuous_pairSlabJets :
    Continuous (fun q : torusC1Submodule E × torusC1Submodule F => pairSlabJets q.1 q.2) := by
  apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
  apply Continuous.prodMk
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact (((continuous_fst.comp continuous_subtype_val).comp
      (continuous_fst.comp continuous_fst)).eval continuous_snd).prodMk
      (((continuous_fst.comp continuous_subtype_val).comp
        (continuous_snd.comp continuous_fst)).eval continuous_snd)
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact continuous_slabDerivativeProd (((continuous_snd.comp continuous_subtype_val).comp
      (continuous_fst.comp continuous_fst)).eval continuous_snd)
      (((continuous_snd.comp continuous_subtype_val).comp
        (continuous_snd.comp continuous_fst)).eval continuous_snd)

omit [CompleteSpace E] in
private theorem continuous_slabJetEval :
    Continuous (fun q : torusC1Submodule E × Torus2 => (q.1.1.1 q.2, q.1.1.2 q.2)) :=
  (((continuous_fst.comp continuous_subtype_val).comp continuous_fst).eval
    continuous_snd).prodMk
    (((continuous_snd.comp continuous_subtype_val).comp continuous_fst).eval continuous_snd)

omit [CompleteSpace E] in
private theorem norm_slabJetEval_le (u : torusC1Submodule E) (x : Torus2) :
    ‖(u.1.1 x, u.1.2 x)‖ ≤ ‖u‖ := by
  change max ‖u.1.1 x‖ ‖u.1.2 x‖ ≤ max ‖u.1.1‖ ‖u.1.2‖
  exact max_le_max (ContinuousMap.norm_coe_le_norm _ _) (ContinuousMap.norm_coe_le_norm _ _)

private theorem hasDerivAt_slabPath_of_eval {r t : ℝ} {U V : ℝ → C(Torus2, E)}
    (hU : ContinuousOn U (Icc r t)) (hV : Continuous V)
    (hD : ∀ s ∈ Ioo r t, ∀ x : Torus2, HasDerivAt (fun q => U q x) (V s x) s)
    {s : ℝ} (hs : s ∈ Ioo r t) : HasDerivAt U (V s) s := by
  apply ((intervalIntegral.integral_hasDerivAt_right (hV.intervalIntegrable r s)
    hV.stronglyMeasurable.stronglyMeasurableAtFilter hV.continuousAt).const_add (U r))
      |>.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with q hq
  ext x
  let ev : C(Torus2, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ x
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hq.1.le
    (ev.continuous.comp_continuousOn (hU.mono (Icc_subset_Icc_right hq.2.le)))
    (fun p (hp : p ∈ Ioo r q) => hD p ⟨hp.1, hp.2.trans hq.2⟩ x)
    ((ev.continuous.comp hV).intervalIntegrable r q)
  change (∫ p in r..q, ev (V p)) = _ at hi
  rw [ev.intervalIntegral_comp_comm (hV.intervalIntegrable r q)] at hi
  change U q x = U r x + ev (∫ p in r..q, V p)
  rw [hi]
  change U q x = U r x + (U q x - U r x)
  abel

private theorem flatSlab_duhamel {a b r t : ℝ} {u : ℝ → Torus2 → E}
    {U G : ℝ → C(Torus2, E)} (hU : Continuous U) (hG : Continuous G)
    (hval : ∀ s ∈ Icc a b, (U s : Torus2 → E) = u s)
    (hu : IsClassicalSolOn (fun s v x => flatLap v x + G s x) (Ioc a b) u)
    (hr : a ≤ r) (hrt : r ≤ t) (ht : t ≤ b) :
    U t = flatHeatOperator (t - r) (U r) + ∫ s in r..t, flatHeatOperator (t - s) (G s) := by
  change U t = flatHeatEvolution (Real.toNNReal (t - r)) (U r) +
    ∫ s in r..t, flatHeatEvolution (Real.toNNReal (t - s)) (G s)
  let V (s : ℝ) : C(Torus2, E) :=
    if hs : s ∈ Ioo a b then flatLaplacianMap (U s) (by
      rw [hval s (Ioo_subset_Icc_self hs)]
      exact (contDiff_torusLift_slice hu.1 (Ioo_subset_Ioc_self hs)).of_le (by simp)) + G s
    else 0
  have hV (s : ℝ) (hs : s ∈ Ioo a b) (x : Torus2) : V s x = flatLap (u s) x + G s x := by
    rw [show V s = _ from dite_eq_left hs]
    change flatLap (U s) x + G s x = _
    rw [hval s (Ioo_subset_Icc_self hs)]
  refine flatHeatEvolution_duhamel hrt hU.continuousOn hG.continuousOn (v := V) ?_ ?_ ?_
  · intro s hs
    let l := (a + s) / 2
    let m := (s + b) / 2
    have hls : a < l ∧ l < s := by dsimp [l]; constructor <;> linarith [hs.1]
    have hsm : s < m ∧ m < b := by dsimp [m]; constructor <;> linarith [hs.2]
    have hlm : l < m := hls.2.trans hsm.1
    have hsub : Icc l m ⊆ Ioo a b := fun _ h => ⟨hls.1.trans_le h.1, h.2.trans_lt hsm.2⟩
    have hu₂ : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
        (Icc l m ×ˢ univ) :=
      (hu.1.of_le (by simp)).mono (prod_mono (hsub.trans Ioo_subset_Ioc_self) Subset.rfl)
    have hLap : Continuous (fun q : Icc l m × Torus2 => flatLap (u q.1) q.2) := by
      apply continuous_torusLift_slab (f := fun s => flatLap (u s))
      unfold flatLap
      refine continuousOn_finsetSum _ fun j _ => ?_
      have h := contDiffOn_torusPartial_lift (f := u) hlm (m := 1)
        (by simpa only [one_add_one_eq_two] using hu₂) j
      exact (contDiffOn_torusPartial_lift (f := fun s => torusPartial j (u s)) hlm (m := 0)
        (by simpa using h) j).continuousOn
    let L := (⟨_, hLap⟩ : C(Icc l m × Torus2, E)).curry
    let W (q : ℝ) := IccExtend hlm.le L q + G q
    have hW : Continuous W := L.continuous.Icc_extend'.add hG
    have hWV (q : ℝ) (hq : q ∈ Icc l m) : W q = V q := by
      ext x
      rw [hV q (hsub hq)]
      simp only [W, ContinuousMap.add_apply, IccExtend_of_mem hlm.le L hq]
      rfl
    rw [← hWV s ⟨hls.2.le, hsm.1.le⟩]
    refine hasDerivAt_slabPath_of_eval hU.continuousOn hW ?_ ⟨hls.2, hsm.1⟩
    intro q hq x
    have hq' := hsub (Ioo_subset_Icc_self hq)
    rw [hWV q (Ioo_subset_Icc_self hq), hV q hq' x]
    apply (hu.2 q (by simpa only [interior_Ioc] using hq') x).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hq'.1 hq'.2] with p hp
    exact congrFun (hval p (Ioo_subset_Icc_self hp)) x
  · intro s hs
    have hs' : s ∈ Ioc a b := ⟨hr.trans_lt hs.1, hs.2.le.trans ht⟩
    rw [hval s (Ioc_subset_Icc_self hs')]
    exact (contDiff_torusLift_slice hu.1 hs').of_le (by simp)
  · intro s hs x
    have hs' : s ∈ Ioo a b := ⟨hr.trans_lt hs.1, hs.2.trans_le ht⟩
    rw [hV s hs', hval s (Ioo_subset_Icc_self hs')]
    rfl

private def slabShift {a b r T : ℝ} (hr : a ≤ r) (hT : r + T ≤ b) :
    C(Icc 0 T, Icc a b) :=
  ⟨fun t => ⟨r + t, by have := t.2.1; linarith, by have := t.2.2; linarith⟩,
    (continuous_const.add continuous_subtype_val).subtype_mk _⟩

private noncomputable def slabDuhamel (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 ≤ T) : C(Icc 0 T, C(Torus2, E)) →L[ℝ] C(Icc 0 T, torusC1Submodule E) :=
  duhamelTimeCLM (X := C(Torus2, E)) (Y := torusC1Submodule E)
    hT (flatHeatSmoothing E) (integrableOn_flatHeatSmoothing E T)

private theorem flatSlab_jet_mild {a b r T : ℝ} {u : ℝ → Torus2 → E}
    (hab : a ≤ b) (hr : a ≤ r) (hT : 0 ≤ T) (hrT : r + T ≤ b)
    (J : C(Icc a b, torusC1Submodule E)) (G : C(Icc a b, C(Torus2, E)))
    (hval : ∀ s : Icc a b, u s = (J s).1.1)
    (hu : IsClassicalSolOn (fun s v x => flatLap v x + IccExtend hab G s x) (Ioc a b) u)
    (t : Icc 0 T) :
    let shift := slabShift hr hrT
    J (shift t) = flatHeatC1 t (J (shift ⟨0, le_rfl, hT⟩)) +
      slabDuhamel E hT (G.comp shift) t := by
  let shift := slabShift hr hrT
  let U₀ : C(Icc a b, C(Torus2, E)) := ⟨fun s => (J s).1.1,
    (continuous_fst.comp continuous_subtype_val).comp J.continuous⟩
  let U := IccExtend hab U₀
  have hval' (s : ℝ) (hs : s ∈ Icc a b) : (U s : Torus2 → E) = u s := by
    rw [show U s = U₀ ⟨s, hs⟩ from IccExtend_of_mem hab U₀ hs]
    exact (hval ⟨s, hs⟩).symm
  have ht : r + (t : ℝ) ≤ b := (shift t).2.2
  have h := flatSlab_duhamel (U := U) (G := IccExtend hab G) U₀.continuous.Icc_extend'
    G.continuous.Icc_extend' hval' hu hr (le_add_of_nonneg_right t.2.1) ht
  change J (shift t) = _
  apply torusC1ValueCLM_injective
  rw [map_add]
  simp only [torusC1ValueCLM_apply, flatHeatC1_value]
  have hd := duhamelTimeCLM_value hT (G.comp shift) t
  change (slabDuhamel E hT (G.comp shift) t).1.1 = _ at hd
  rw [hd]
  have hst : (r + (t : ℝ)) - r = t := by ring
  dsimp only [U] at h
  have hr' : r ∈ Icc a b := ⟨hr, by linarith [t.2.1]⟩
  rw [hst, IccExtend_of_mem hab U₀ (show r + (t : ℝ) ∈ Icc a b from (shift t).2),
    IccExtend_of_mem hab U₀ hr'] at h
  have hz₀ : slabShift hr hrT ⟨0, le_rfl, hT⟩ = (⟨r, hr'⟩ : Icc a b) :=
    Subtype.ext (add_zero r)
  rw [hz₀]
  change (J (shift t)).1.1 = flatHeatOperator (t : ℝ) (J ⟨r, hr'⟩).1.1 + _ at h
  rw [h]
  congr 1
  have hi := intervalIntegral.integral_comp_add_left
    (fun s => flatHeatOperator (r + (t : ℝ) - s) (IccExtend hab G s))
    (a := (0 : ℝ)) (b := (t : ℝ)) r
  rw [add_zero] at hi
  rw [← hi]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le t.2.1] at hs
  have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans t.2.2⟩
  rw [show r + (t : ℝ) - (r + s) = (t : ℝ) - s by ring,
    IccExtend_of_mem hab G (show r + s ∈ Icc a b from (shift ⟨s, hs'⟩).2),
    projIcc_of_mem hT hs']
  rfl

private theorem slabMild_eq_of_small {T L : ℝ} (hT : 0 ≤ T)
    (u v : C(Icc 0 T, torusC1Submodule E)) (f g : C(Icc 0 T, C(Torus2, E)))
    (w : torusC1Submodule E)
    (hu : ∀ z : Icc 0 T, u z = flatHeatC1 z w + slabDuhamel E hT f z)
    (hv : ∀ z : Icc 0 T, v z = flatHeatC1 z w + slabDuhamel E hT g z)
    (hLip : ‖f - g‖ ≤ L * ‖u - v‖)
    (hsmall : (∫ s in Ioc 0 T, ‖flatHeatSmoothing E s‖) * L < 1) : u = v := by
  let Q := slabDuhamel E hT
  have hdiff : u - v = Q (f - g) := by
    ext z : 1
    rw [ContinuousMap.sub_apply, map_sub, ContinuousMap.sub_apply, hu, hv]
    abel
  let mass := ∫ s in Ioc 0 T, ‖flatHeatSmoothing E s‖
  have hm : 0 ≤ mass := by
    apply integral_nonneg
    intro s
    change (0 : ℝ) ≤ ‖flatHeatSmoothing E s‖
    exact norm_nonneg (flatHeatSmoothing E s)
  have hQ : ‖Q‖ ≤ mass := norm_duhamelTimeCLM_le _ _ _
  have hbound : ‖u - v‖ ≤ (mass * L) * ‖u - v‖ := by
    calc
      ‖u - v‖ = ‖Q (f - g)‖ := congrArg norm hdiff
      _ ≤ ‖Q‖ * ‖f - g‖ := Q.le_opNorm _
      _ ≤ mass * (L * ‖u - v‖) := mul_le_mul hQ hLip (norm_nonneg _) hm
      _ = _ := by rw [mul_assoc]
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  by_contra hn
  have hp := lt_of_le_of_ne (norm_nonneg (u - v)) (Ne.symm hn)
  exact (not_lt_of_ge hbound) (by simpa only [one_mul] using mul_lt_mul_of_pos_right hsmall hp)

private theorem flatSlab_short_eq {a b r t : ℝ} (hab : a ≤ b)
    (hr : a ≤ r) (hrt : r < t) (htb : t ≤ b)
    {u₀ v₀ : ℝ → Torus2 → E}
    (U V : C(Icc a b, torusC1Submodule E)) (F G : C(Icc a b, C(Torus2, E)))
    (hU : ∀ q : Icc a b, u₀ q = (U q).1.1)
    (hV : ∀ q : Icc a b, v₀ q = (V q).1.1)
    (hu : IsClassicalSolOn (fun s v x => flatLap v x + IccExtend hab F s x) (Ioc a b) u₀)
    (hv : IsClassicalSolOn (fun s v x => flatLap v x + IccExtend hab G s x) (Ioc a b) v₀)
    {K : ℝ} (hsmall : (∫ s in Ioc 0 (t - r), ‖flatHeatSmoothing E s‖) * K < 1)
    (hleft : U ⟨r, hr, hrt.le.trans htb⟩ = V ⟨r, hr, hrt.le.trans htb⟩)
    (hrT : r + (t - r) ≤ b)
    (hLip : let shift := slabShift hr hrT
      ‖F.comp shift - G.comp shift‖ ≤ K * ‖U.comp shift - V.comp shift‖) :
    U ⟨t, hr.trans hrt.le, htb⟩ = V ⟨t, hr.trans hrt.le, htb⟩ := by
  let T := t - r
  have hT : 0 ≤ T := sub_nonneg.mpr hrt.le
  let shift := slabShift hr hrT
  let z₀ : Icc 0 T := ⟨0, le_rfl, hT⟩
  have e₀ : shift z₀ = (⟨r, hr, hrt.le.trans htb⟩ : Icc a b) := Subtype.ext (add_zero r)
  have he : U (shift z₀) = V (shift z₀) := by rw [e₀]; exact hleft
  have hEq : U.comp shift = V.comp shift := by
    refine slabMild_eq_of_small hT _ _ _ _ (U (shift z₀))
      (flatSlab_jet_mild hab hr hT hrT U F hU hu) ?_ hLip hsmall
    intro z
    rw [he]
    exact flatSlab_jet_mild hab hr hT hrT V G hV hv z
  let z : Icc 0 T := ⟨T, hT, le_rfl⟩
  have e : shift z = (⟨t, hr.trans hrt.le, htb⟩ : Icc a b) :=
    Subtype.ext (by dsimp [shift, slabShift, z, T]; ring)
  exact e ▸ (show U (shift z) = V (shift z) from ContinuousMap.congr_fun hEq z)

end FlatSlab

section System

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem systemSlabForce_eq (S : YMHSetting n 𝔤 V)
    (B C : torusC1Submodule (OneFormVal 𝔤)) (H : torusC1Submodule V)
    (hB : ContDiff ℝ 1 (B.1.1 ∘ torusProj))
    (hC : ContDiff ℝ 2 (C.1.1 ∘ torusProj)) (hH : ContDiff ℝ 2 (H.1.1 ∘ torusProj))
    (x : Torus2) :
    let p := pairSlabJets C H
    let f := systemSlabForce S ((B.1.1 x, B.1.2 x), (p.1.1 x, p.1.2 x))
    covLapCurv S S.bracket B.1.1 C.1.1 x + deterministicConnectionForce S B.1.1 C.1.1 H.1.1 x =
        flatLap C.1.1 x + f.1 ∧
      covLap (higgsAct S) B.1.1 H.1.1 x + deterministicHiggsForce S B.1.1 C.1.1 H.1.1 x =
        flatLap H.1.1 x + f.2 := by
  dsimp only
  constructor
  · have h := covLapCurv_eq_sum_torusPartial_add S S.bracket.toContinuousBilinearMap hB hC x
    change covLapCurv S S.bracket _ _ _ = _ at h
    rw [h]
    apply PiLp.ext
    intro i
    simp only [flatLap, deterministicConnectionForce, backgroundDeturckForce,
      deterministicHiggsCurrent, covLapCurvFirstOrder_apply, covLapCurvZerothOrder_apply,
      covLapFirstOrder, covLapZerothOrder, curvature, covD, systemSlabForce,
      systemSlabPolynomial, pairSlabJets, ContinuousMap.prodMk,
      ContinuousMap.coe_mk, ContinuousLinearMap.prod_apply, PiLp.proj_apply,
      torusPartial_component_of_torusC1, torusPartial_eq_torusC1Submodule_snd,
      LinearMap.toContinuousBilinearMap_apply, LinearMap.coe_toContinuousLinearMap',
      LinearMap.compr₂_apply, TensorProduct.mk_apply, PiLp.add_apply,
      smul_apply, add_apply, ContinuousLinearMap.comp_apply, LinearMap.comp_apply,
      ContinuousLinearMap.coeLM_apply, Pi.add_apply,
      Fin.sum_univ_two]
    abel
  · have h := covLap_eq_sum_torusPartial_add S.ρStar.toContinuousLinearMap hB hH x
    have hmetric (v : V) : (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) v v = ‖v‖ ^ 2 :=
      real_inner_self_eq_norm_sq v
    change covLap (higgsAct S) _ _ _ = _ at h
    rw [h]
    simp only [flatLap, deterministicHiggsForce, covLapFirstOrder, covLapZerothOrder,
      covD, systemSlabForce, systemSlabPolynomial, pairSlabJets,
      ContinuousMap.prodMk, ContinuousMap.coe_mk, ContinuousLinearMap.prod_apply,
      PiLp.proj_apply, torusPartial_component_of_torusC1, torusPartial_eq_torusC1Submodule_snd,
      smul_apply, add_apply,
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
      ContinuousLinearMap.coeLM_apply, ContinuousLinearMap.coe_coe, hmetric,
      Fin.sum_univ_two]
    abel

private noncomputable def slabPathForce {X : Type*} [TopologicalSpace X]
    (S : YMHSetting n 𝔤 V) (B : C(X, torusC1Submodule (OneFormVal 𝔤)))
    (U : C(X, torusC1Submodule (SystemValue 𝔤 V))) : C(X, C(Torus2, SystemValue 𝔤 V)) :=
  (⟨fun p : X × Torus2 => systemSlabForce S
      (((B p.1).1.1 p.2, (B p.1).1.2 p.2), ((U p.1).1.1 p.2, (U p.1).1.2 p.2)),
    (contDiff_systemSlabForce S).continuous.comp
      ((continuous_slabJetEval.comp ((B.continuous.comp continuous_fst).prodMk
        continuous_snd)).prodMk
        (continuous_slabJetEval.comp
        ((U.continuous.comp continuous_fst).prodMk continuous_snd)))⟩ :
    C(X × Torus2, SystemValue 𝔤 V)).curry

private theorem slabPathForce_apply {X : Type*} [TopologicalSpace X]
    (S : YMHSetting n 𝔤 V) (B : C(X, torusC1Submodule (OneFormVal 𝔤)))
    (U : C(X, torusC1Submodule (SystemValue 𝔤 V))) (t : X) (x : Torus2) :
    slabPathForce S B U t x = systemSlabForce S
      (((B t).1.1 x, (B t).1.2 x), ((U t).1.1 x, (U t).1.2 x)) := rfl

private theorem norm_slabPathForce_comp_sub_le {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [CompactSpace Y]
    (S : YMHSetting n 𝔤 V) (B : C(X, torusC1Submodule (OneFormVal 𝔤)))
    (U V' : C(X, torusC1Submodule (SystemValue 𝔤 V))) (i : C(Y, X)) {R : ℝ} {K : ℝ≥0}
    (hK : LipschitzOnWith K (systemSlabForce S) (Metric.closedBall 0 R))
    (hB : ‖B‖ ≤ R) (hU : ‖U‖ ≤ R) (hV : ‖V'‖ ≤ R) :
    ‖(slabPathForce S B U).comp i - (slabPathForce S B V').comp i‖ ≤
      (K : ℝ) * ‖U.comp i - V'.comp i‖ := by
  have hN : 0 ≤ (K : ℝ) * ‖U.comp i - V'.comp i‖ := by positivity
  refine (ContinuousMap.norm_le _ hN).2 fun t => (ContinuousMap.norm_le _ hN).2 fun x => ?_
  let p (J : C(X, torusC1Submodule (SystemValue 𝔤 V))) :=
    (((B (i t)).1.1 x, (B (i t)).1.2 x), ((J (i t)).1.1 x, (J (i t)).1.2 x))
  have hp (J : C(X, torusC1Submodule (SystemValue 𝔤 V))) (hJ : ‖J‖ ≤ R) :
      p J ∈ Metric.closedBall 0 R := by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le ((norm_slabJetEval_le (B (i t)) x).trans ((B.norm_coe_le_norm _).trans hB))
      ((norm_slabJetEval_le (J (i t)) x).trans ((J.norm_coe_le_norm _).trans hJ))
  simp only [ContinuousMap.sub_apply, ContinuousMap.comp_apply, slabPathForce_apply]
  change ‖systemSlabForce S (p U) - systemSlabForce S (p V')‖ ≤ _
  rw [← dist_eq_norm]
  refine (hK.dist_le_mul _ (hp U hU) _ (hp V' hV)).trans ?_
  rw [dist_eq_norm, Prod.norm_def, show (p U - p V').1 = 0 from sub_self _, norm_zero,
    max_eq_right (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left ((norm_slabJetEval_le ((U.comp i - V'.comp i) t) x).trans
    ((U.comp i - V'.comp i).norm_coe_le_norm t)) K.2

private theorem systemSlab_isClassical (S : YMHSetting n 𝔤 V) {a b : ℝ} (hab : a < b)
    {B C : ℝ → Torus2 → OneFormVal 𝔤} {H : ℝ → Torus2 → V}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hC : IsClassicalSolOn (fun t ψ x => covLapCurv S S.bracket (B t) ψ x +
      deterministicConnectionForce S (B t) ψ (H t) x) (Ioc a b) C)
    (hH : IsClassicalSolOn (fun t φ x => covLap (higgsAct S) (B t) φ x +
      deterministicHiggsForce S (B t) (C t) φ x) (Ioc a b) H)
    (JB JC : C(Icc a b, torusC1Submodule (OneFormVal 𝔤)))
    (JH : C(Icc a b, torusC1Submodule V))
    (hJ : ∀ t : Icc a b, B t = (JB t).1.1 ∧ C t = (JC t).1.1 ∧ H t = (JH t).1.1) :
    let J : C(Icc a b, torusC1Submodule (SystemValue 𝔤 V)) :=
      ⟨fun t => pairSlabJets (JC t) (JH t),
        continuous_pairSlabJets.comp (JC.continuous.prodMk JH.continuous)⟩
    IsClassicalSolOn (fun t u x => flatLap u x + IccExtend hab.le (slabPathForce S JB J) t x)
      (Ioc a b) (fun t x => (C t x, H t x)) := by
  dsimp only
  refine ⟨hC.1.prodMk hH.1, ?_⟩
  intro t ht x
  have ht' : t ∈ Ioc a b := interior_subset ht
  let q : Icc a b := ⟨t, Ioc_subset_Icc_self ht'⟩
  rcases hJ q with ⟨hJB, hJC, hJH⟩
  change B t = (JB q).1.1 at hJB
  change C t = (JC q).1.1 at hJC
  change H t = (JH q).1.1 at hJH
  have hspB := (contDiff_torusLift_slice hB q.2).of_le
    (show (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
  have hspC := (contDiff_torusLift_slice hC.1 ht').of_le
    (show (2 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
  have hspH := (contDiff_torusLift_slice hH.1 ht').of_le
    (show (2 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
  have h := systemSlabForce_eq S (JB q) (JC q) (JH q)
    (hJB ▸ hspB) (hJC ▸ hspC) (hJH ▸ hspH) x
  have hfst := torusLaplacian_continuousLinearMap (u := fun y => (C t y, H t y))
    (ContinuousLinearMap.fst ℝ (OneFormVal 𝔤) V) (hspC.prodMk hspH) x
  have hsnd := torusLaplacian_continuousLinearMap (u := fun y => (C t y, H t y))
    (ContinuousLinearMap.snd ℝ (OneFormVal 𝔤) V) (hspC.prodMk hspH) x
  change flatLap (C t) x = (flatLap (fun y => (C t y, H t y)) x).1 at hfst
  change flatLap (H t) x = (flatLap (fun y => (C t y, H t y)) x).2 at hsnd
  refine (HasDerivAt.prodMk (hC.2 t ht x) (hH.2 t ht x)).congr_deriv ?_
  apply Prod.ext
  · change covLapCurv S S.bracket (B t) (C t) x +
      deterministicConnectionForce S (B t) (C t) (H t) x =
        (flatLap (fun y => (C t y, H t y)) x).1 + _
    rw [← hfst, IccExtend_of_mem hab.le _ q.2, hJB, hJC, hJH]
    exact h.1
  · change covLap (higgsAct S) (B t) (H t) x + deterministicHiggsForce S (B t) (C t) (H t) x =
      (flatLap (fun y => (C t y, H t y)) x).2 + _
    rw [← hsnd, IccExtend_of_mem hab.le _ q.2, hJB, hJC, hJH]
    exact h.2

private theorem systemSlab_short_eq (S : YMHSetting n 𝔤 V) {a b r t : ℝ} (hab : a < b)
    (hr : a ≤ r) (hrt : r < t) (htb : t ≤ b)
    {u₀ u₀' : ℝ → Torus2 → SystemValue 𝔤 V}
    (JB : C(Icc a b, torusC1Submodule (OneFormVal 𝔤)))
    (U U' : C(Icc a b, torusC1Submodule (SystemValue 𝔤 V)))
    (hU : ∀ q : Icc a b, u₀ q = (U q).1.1)
    (hU' : ∀ q : Icc a b, u₀' q = (U' q).1.1)
    (hsol : IsClassicalSolOn
      (fun s v x => flatLap v x + IccExtend hab.le (slabPathForce S JB U) s x) (Ioc a b) u₀)
    (hsol' : IsClassicalSolOn
      (fun s v x => flatLap v x + IccExtend hab.le (slabPathForce S JB U') s x) (Ioc a b) u₀')
    {R : ℝ} {K : ℝ≥0} (hK : LipschitzOnWith K (systemSlabForce S) (Metric.closedBall 0 R))
    (hJB : ‖JB‖ ≤ R) (hR : ‖U‖ ≤ R) (hR' : ‖U'‖ ≤ R)
    (hsmall : (∫ s in Ioc 0 (t - r), ‖flatHeatSmoothing (SystemValue 𝔤 V) s‖) * (K : ℝ) < 1)
    (hleft₀ : U ⟨r, hr, hrt.le.trans htb⟩ = U' ⟨r, hr, hrt.le.trans htb⟩) :
    U ⟨t, hr.trans hrt.le, htb⟩ = U' ⟨t, hr.trans hrt.le, htb⟩ := by
  have hrT : r + (t - r) ≤ b := by linarith
  have hLip := norm_slabPathForce_comp_sub_le S JB U U' (slabShift hr hrT) hK hJB hR hR'
  exact flatSlab_short_eq hab.le hr hrt htb U U' (slabPathForce S JB U) (slabPathForce S JB U')
    hU hU' hsol hsol' hsmall hleft₀ hrT hLip

/-- NEW (gap G1, L6921 and the uniqueness companion). Positive-slab uniqueness from one time
slice. Two classical solutions of the expanded system on (a, b] that are continuous into the
first-jet space on [a, b] and agree at the slice a agree on [a, b]. It is used both to glue a
restart onto an existing branch in the continuation and to pass from short-prefix equality to
equality through T in the uniqueness companion. -/
theorem deterministicSystem_eqOn_of_eq_left (S : YMHSetting n 𝔤 V)
    {a b : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hab : a < b)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc a b ×ˢ univ))
    {C C' : ℝ → Torus2 → OneFormVal 𝔤} {H H' : ℝ → Torus2 → V}
    (hC : IsClassicalSolOn (fun t ψ x => covLapCurv S S.bracket (B t) ψ x +
      deterministicConnectionForce S (B t) ψ (H t) x) (Ioc a b) C)
    (hH : IsClassicalSolOn (fun t φ x => covLap (higgsAct S) (B t) φ x +
      deterministicHiggsForce S (B t) (C t) φ x) (Ioc a b) H)
    (hC' : IsClassicalSolOn (fun t ψ x => covLapCurv S S.bracket (B t) ψ x +
      deterministicConnectionForce S (B t) ψ (H' t) x) (Ioc a b) C')
    (hH' : IsClassicalSolOn (fun t φ x => covLap (higgsAct S) (B t) φ x +
      deterministicHiggsForce S (B t) (C' t) φ x) (Ioc a b) H')
    (hJ : ∃ (JC JC' : ContinuousMap (Icc a b) (torusC1Submodule (OneFormVal 𝔤)))
      (JH JH' : ContinuousMap (Icc a b) (torusC1Submodule V)),
      ∀ t : Icc a b, C t = (JC t).1.1 ∧ C' t = (JC' t).1.1 ∧
        H t = (JH t).1.1 ∧ H' t = (JH' t).1.1)
    (h₀ : C a = C' a ∧ H a = H' a) :
    ∀ t ∈ Icc a b, C t = C' t ∧ H t = H' t := by
  classical
  obtain ⟨JB, hJB⟩ := exists_torusC1Path_of_contDiffOn hab hB
  obtain ⟨JC, JC', JH, JH', hJ⟩ := hJ
  let E := SystemValue 𝔤 V
  let U : C(Icc a b, torusC1Submodule E) := ⟨fun t => pairSlabJets (JC t) (JH t),
    continuous_pairSlabJets.comp (JC.continuous.prodMk JH.continuous)⟩
  let U' : C(Icc a b, torusC1Submodule E) := ⟨fun t => pairSlabJets (JC' t) (JH' t),
    continuous_pairSlabJets.comp (JC'.continuous.prodMk JH'.continuous)⟩
  have hU (t : Icc a b) : (fun x => (C t x, H t x)) = (U t).1.1 := by
    funext x
    exact Prod.ext (congrFun (hJ t).1 x) (congrFun (hJ t).2.2.1 x)
  have hU' (t : Icc a b) : (fun x => (C' t x, H' t x)) = (U' t).1.1 := by
    funext x
    exact Prod.ext (congrFun (hJ t).2.1 x) (congrFun (hJ t).2.2.2 x)
  have hsol := systemSlab_isClassical S hab hB hC hH JB JC JH
    (fun t => ⟨hJB t, (hJ t).1, (hJ t).2.2.1⟩)
  have hsol' := systemSlab_isClassical S hab hB hC' hH' JB JC' JH'
    (fun t => ⟨hJB t, (hJ t).2.1, (hJ t).2.2.2⟩)
  let R := max ‖JB‖ (max ‖U‖ ‖U'‖)
  obtain ⟨K, hK⟩ := (contDiff_systemSlabForce S).contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_closedBall (0 : SpatialJet (OneFormVal 𝔤) × SpatialJet E) R)
    (isCompact_closedBall _ _)
  have hsmall : ∀ᶠ l in 𝓝[>] (0 : ℝ), (∫ s in Ioc 0 l, ‖flatHeatSmoothing E s‖) * (K : ℝ) < 1 := by
    have hlim := (tendsto_integral_flatHeatSmoothing_norm (E := E)).mul_const (K : ℝ)
    rw [zero_mul] at hlim
    exact hlim.eventually (Iio_mem_nhds zero_lt_one)
  obtain ⟨δ, hδ, hδsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
  let D := {r : ℝ | IccExtend hab.le U r = IccExtend hab.le U' r}
  have hD : IsClosed D := isClosed_eq U.continuous.Icc_extend' U'.continuous.Icc_extend'
  have ha : a ∈ D := by
    let a₀ : Icc a b := ⟨a, left_mem_Icc.mpr hab.le⟩
    change IccExtend hab.le U a = IccExtend hab.le U' a
    rw [IccExtend_of_mem hab.le U (left_mem_Icc.mpr hab.le),
      IccExtend_of_mem hab.le U' (left_mem_Icc.mpr hab.le)]
    apply torusC1_ext_value
    intro x
    rw [← congrFun (hU a₀) x, ← congrFun (hU' a₀) x]
    exact Prod.ext (congrFun h₀.1 x) (congrFun h₀.2 x)
  have hall : Icc a b ⊆ D := by
    apply (hD.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin ha
    rintro r ⟨hrD, hr⟩
    refine mem_of_superset (Ioo_mem_nhdsGT (show r < min b (r + δ) by
      exact lt_min hr.2 (lt_add_of_pos_right r hδ))) ?_
    intro t ht
    have htb := (lt_min_iff.mp ht.2).1.le
    have hsmall := hδsmall ⟨sub_pos.mpr ht.1, by linarith [(lt_min_iff.mp ht.2).2]⟩
    have hr' := Ico_subset_Icc_self hr
    change IccExtend hab.le U r = IccExtend hab.le U' r at hrD
    rw [IccExtend_of_mem hab.le U hr', IccExtend_of_mem hab.le U' hr'] at hrD
    have he := systemSlab_short_eq S hab hr.1 ht.1 htb JB U U' hU hU' hsol hsol'
      hK (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) hsmall hrD
    have ht' : t ∈ Icc a b := ⟨hr.1.trans ht.1.le, htb⟩
    change IccExtend hab.le U t = IccExtend hab.le U' t
    rw [IccExtend_of_mem hab.le U ht', IccExtend_of_mem hab.le U' ht']
    exact he
  intro t ht
  have he := hall ht
  change IccExtend hab.le U t = IccExtend hab.le U' t at he
  rw [IccExtend_of_mem hab.le U ht, IccExtend_of_mem hab.le U' ht] at he
  have hv : (fun x => (C t x, H t x)) = fun x => (C' t x, H' t x) := by
    rw [hU ⟨t, ht⟩, hU' ⟨t, ht⟩, he]
  exact ⟨funext fun x => congrArg Prod.fst (congrFun hv x),
    funext fun x => congrArg Prod.snd (congrFun hv x)⟩

end System

section MildRestart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem exists_slabMild_of_contraction {T R M L : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R)
    (hL : 0 ≤ L) (w : torusC1Submodule E)
    (F : C(Icc 0 T, torusC1Submodule E) → C(Icc 0 T, C(Torus2, E)))
    (hF : ∀ u, ‖u‖ ≤ R → ‖F u‖ ≤ M)
    (hLip : ∀ u v, ‖u‖ ≤ R → ‖v‖ ≤ R → ‖F u - F v‖ ≤ L * ‖u - v‖)
    (hball : ‖w‖ + (∫ s in Ioc 0 T, ‖flatHeatSmoothing E s‖) * M ≤ R)
    (hsmall : (∫ s in Ioc 0 T, ‖flatHeatSmoothing E s‖) * L < 1) :
    ∃ u : C(Icc 0 T, torusC1Submodule E), ‖u‖ ≤ R ∧
      ∀ t : Icc 0 T, u t = flatHeatC1 t w + slabDuhamel E hT (F u) t := by
  let Q := slabDuhamel E hT
  let mass := ∫ s in Ioc 0 T, ‖flatHeatSmoothing E s‖
  have hm : 0 ≤ mass := by
    apply integral_nonneg
    intro s
    change (0 : ℝ) ≤ ‖flatHeatSmoothing E s‖
    exact norm_nonneg (flatHeatSmoothing E s)
  have hQ : ‖Q‖ ≤ mass := norm_duhamelTimeCLM_le _ _ _
  let A : C(Icc 0 T, torusC1Submodule E) := ⟨fun t => flatHeatC1 t w,
    (continuousOn_flatHeatC1 w).comp_continuous continuous_subtype_val (fun t => t.2.1)⟩
  have hA : ‖A‖ ≤ ‖w‖ := (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t => norm_flatHeatC1_le t w
  let Φ (u : C(Icc 0 T, torusC1Submodule E)) := A + Q (F u)
  let D := Metric.closedBall (0 : C(Icc 0 T, torusC1Submodule E)) R
  have memD (u : C(Icc 0 T, torusC1Submodule E)) : u ∈ D ↔ ‖u‖ ≤ R := by
    rw [show D = Metric.closedBall 0 R from rfl, Metric.mem_closedBall, dist_zero_right]
  have hmap : MapsTo Φ D D := by
    intro u hu
    apply (memD _).2
    exact (norm_add_le _ _).trans ((add_le_add hA ((Q.le_opNorm (F u)).trans
      (mul_le_mul hQ (hF u ((memD u).1 hu)) (norm_nonneg _) hm))).trans hball)
  let k : ℝ≥0 := ⟨mass * L, mul_nonneg hm hL⟩
  have hc : ContractingWith k (hmap.restrict Φ D D) := by
    refine ⟨hsmall, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    change dist (Φ u.val) (Φ v.val) ≤ (mass * L) * dist u.val v.val
    simp only [Φ, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub]
    calc
      _ ≤ ‖Q‖ * ‖F u.val - F v.val‖ := Q.le_opNorm _
      _ ≤ mass * (L * ‖u.val - v.val‖) :=
        mul_le_mul hQ (hLip _ _ ((memD _).1 u.2) ((memD _).1 v.2)) (norm_nonneg _) hm
      _ = _ := (mul_assoc ..).symm
  obtain ⟨u, hu, hfix, _⟩ := ContractingWith.exists_fixedPoint'
    (s := D) Metric.isClosed_closedBall.isComplete hmap hc ((memD 0).2 (by simpa using hR))
    (edist_ne_top _ _)
  exact ⟨u, (memD u).1 hu, fun t => ContinuousMap.congr_fun hfix.symm t⟩

private theorem slabDuhamel_eq_rough {T : ℝ} (hT : 0 ≤ T) (hT₁ : T ≤ 1)
    (f : C(Icc 0 T, C(Torus2, E))) (t : Icc 0 T) :
    slabDuhamel E hT f t = roughFlatJetDuhamel hT 0 f t := by
  have hval := duhamelTimeCLM_value hT f t
  change (slabDuhamel E hT f t).1.1 = _ at hval
  apply torusC1_ext_value
  intro x
  rw [hval]
  rcases t.2.1.eq_or_lt with hz | ht
  · simp only [← hz, intervalIntegral.integral_same, roughFlatJetDuhamel]
    rfl
  · rw [roughFlatJetDuhamel_value_eq_integral hT hT₁ zero_lt_one f ⟨ht, t.2.2⟩]
    congr 1
    apply intervalIntegral.integral_congr_Ioo_of_le ht.le
    intro s hs
    have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans t.2.2⟩
    change flatHeatOperator ((t : ℝ) - s) (f (projIcc 0 T hT s)) =
      flatHeatOperator ((t : ℝ) - s) (s ^ (-(0 : ℝ)) • IccExtend hT f s)
    rw [projIcc_of_mem hT hs', neg_zero, Real.rpow_zero, one_smul, IccExtend_of_mem hT f hs']

private theorem heatC1_restart {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (j k : torusC1Submodule E) :
    flatHeatC1 (r + t) j + flatHeatC1 t k = flatHeatC1 t (flatHeatC1 r j + k) := by
  apply torusC1ValueCLM_injective
  simp only [map_add, torusC1ValueCLM_apply, flatHeatC1_value]
  change flatHeatOperator (r + t) j.1.1 + flatHeatOperator t k.1.1 =
    flatHeatOperator t (flatHeatOperator r j.1.1 + k.1.1)
  rw [map_add]
  congr 1
  simp only [flatHeatOperator]
  rw [← flatHeatEvolution_add, Real.toNNReal_add_toNNReal ht hr, add_comm t r]

private theorem isPositiveJetMild_of_slabMild {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ E]
    {T : ℝ} (hT : 0 ≤ T) (hT₁ : T ≤ 1)
    (Ψ : P × SpatialJet E → E) (bg : ℝ → Torus2 → P)
    (w : torusC1Submodule E) (J : C(Icc 0 T, torusC1Submodule E))
    (f : C(Icc 0 T, C(Torus2, E)))
    (hf : ∀ t x, f t x = Ψ (bg t x, (J t).1.1 x, (J t).1.2 x))
    (hJ : ∀ t : Icc 0 T, J t = flatHeatC1 t w + slabDuhamel E hT f t) :
    IsPositiveJetMild Ψ univ (fun t => bg t) (positiveSlabRestrict J) := by
  refine ⟨fun _ _ => mem_univ _, ?_⟩
  intro r l hr hl _ hrl
  obtain ⟨g, hg, hG⟩ := exists_roughFlatJetDuhamel_restart_shift hT hT₁ zero_lt_one f hr hl hrl
  let i := slabShift hr.le hrl
  refine ⟨g, ?_, ?_⟩
  · intro s x
    have hs : (r + (s : ℝ)) ∈ Icc 0 T := (i s).2
    rw [hg s]
    change ((r + (s : ℝ)) ^ (-(0 : ℝ)) • IccExtend hT f (r + (s : ℝ))) x = _
    rw [neg_zero, Real.rpow_zero, one_smul, IccExtend_of_mem hT f hs]
    exact hf (i s) x
  · intro s
    let s₀ : Icc 0 l := ⟨0, le_rfl, hl⟩
    let r₀ : Icc 0 T := ⟨r, hr.le, by linarith⟩
    have hr₀ : i s₀ = r₀ := Subtype.ext (add_zero r)
    have hD (t : Icc 0 T) : J t = flatHeatC1 t w + roughFlatJetDuhamel hT 0 f t :=
      (hJ t).trans (congrArg _ (slabDuhamel_eq_rough hT hT₁ f t))
    change J (i s) = flatHeatC1 s (J (i s₀)) + roughFlatJetDuhamel hl 0 g s
    rw [hr₀, hD (i s), hD r₀]
    change flatHeatC1 (r + (s : ℝ)) w + roughFlatJetDuhamel hT 0 f (r + (s : ℝ)) =
      flatHeatC1 s (flatHeatC1 r w + roughFlatJetDuhamel hT 0 f r) + _
    rw [hG s, ← add_assoc, heatC1_restart hr.le s.2.1]

universe u

private theorem isClassicalSolOn_of_positiveSlabMild
    {X P : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {T : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1) {Ψ : P × SpatialJet X → X}
    (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ) {bg : ℝ → Torus2 → P}
    (hBg : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => bg q.1 (torusProj q.2))
      (Ioc 0 T ×ˢ univ))
    (J : C(Icc 0 T, torusC1Submodule X))
    (hM : IsPositiveJetMild Ψ univ (fun t => bg t) (positiveSlabRestrict J)) :
    let K (s : ℝ) := J (projIcc 0 T hT.le s)
    IsClassicalSolOn (fun t v x => flatLap v x + Ψ (bg t x, (K t).1.1 x, (K t).1.2 x))
      (Ioc 0 T) (fun t => (K t).1.1) := by
  intro K
  let Pj := positiveSlabRestrict J
  have hJ (s : Ioc 0 T) : Pj s = K s := by
    change J ⟨s, s.2.1.le, s.2.2⟩ = J (projIcc 0 T hT.le s)
    rw [projIcc_of_mem hT.le ⟨s.2.1.le, s.2.2⟩]
  have hSmooth := hM.contDiffOn_infty_positiveSlab hT₁ isOpen_univ hΨ.contDiffOn hBg
    (v := fun t => (K t).1.1) (fun t => congrArg (fun w : torusC1Submodule X =>
      (w.1.1 : Torus2 → X)) (hJ t))
  refine ⟨hSmooth, ?_⟩
  obtain ⟨Bg, hJB⟩ := exists_torusFirstJetPath_of_contDiffOn_Ioc
    (hBg.of_le (show (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp))
  have hM' : IsPositiveJetMild Ψ univ (fun t x => (Bg t).1.1 x) Pj := by
    rw [show (fun t x => (Bg t).1.1 x) = (fun t : Ioc (0 : ℝ) T => bg t) from
      funext (fun t => funext (hJB t))]
    exact hM
  obtain ⟨W, hW⟩ := hM'.exists_firstJetPartials isOpen_univ
    ((hΨ.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).contDiffOn) Bg Pj
  intro t ht x
  rw [interior_Ioc] at ht
  let r := t / 2
  have hr : 0 < r := half_pos ht.1
  have hrt : r < t := half_lt_self ht.1
  have hrT : r ≤ T := hrt.le.trans ht.2.le
  have hl : T - r ≤ 1 := by linarith
  let τ : Icc r T := ⟨t, hrt.le, ht.2.le⟩
  obtain ⟨F, hF, hD⟩ := hM.exists_window_derivative W hW hr hrT le_rfl hl
  let tₚ : Ioc 0 T := ⟨t, ht.1, ht.2.le⟩
  have hEval := (ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivWithinAt t (hD τ)
  have hLap := flatLaplacianMap_eq_sum_of_firstJets (Pj tₚ) (fun j => W j tₚ)
    (fun j => hW j tₚ) (contDiff_two_of_torusFirstJet_partials _ _ (fun j => hW j tₚ))
  have hLap' : (∑ j, torusFirstJetPartialCLM j (W j tₚ)) x = flatLap (K t).1.1 x := by
    rw [← hLap]
    change flatLap (Pj tₚ).1.1 x = _
    rw [hJ tₚ]
  have hF' : F τ x = Ψ (bg t x, (K t).1.1 x, (K t).1.2 x) :=
    (hF τ x).trans (congrArg (fun z : torusC1Submodule X => Ψ (bg t x, z.1.1 x, z.1.2 x))
      (hJ tₚ))
  change HasDerivWithinAt _ ((∑ j, torusFirstJetPartialCLM j (W j tₚ)) x + F τ x)
    (Icc r T) t at hEval
  rw [hLap', hF'] at hEval
  apply (hEval.hasDerivAt (mem_of_superset (Ioo_mem_nhds hrt ht.2) Ioo_subset_Icc_self))
    |>.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hrt ht.2] with s hs
  have hs' := Ioo_subset_Icc_self hs
  change (K s).1.1 x = (Pj ⟨(projIcc r T hrT s : ℝ),
    hr.trans_le (projIcc r T hrT s).2.1, (projIcc r T hrT s).2.2⟩).1.1 x
  rw [projIcc_of_mem hrT hs']
  exact congrArg (fun z : torusC1Submodule X => z.1.1 x) (hJ ⟨s, hr.trans hs.1, hs.2.le⟩).symm

end MildRestart

section Restart

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem norm_pairSlabJets_le {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (u : torusC1Submodule X) (v : torusC1Submodule Y) :
    ‖pairSlabJets u v‖ ≤ ‖u‖ + ‖v‖ := by
  let N := ‖u‖ + ‖v‖
  have hN : 0 ≤ N := by dsimp [N]; positivity
  change max ‖(pairSlabJets u v).1.1‖ ‖(pairSlabJets u v).1.2‖ ≤ N
  apply max_le
  · apply (ContinuousMap.norm_le _ hN).2
    intro x
    change max ‖u.1.1 x‖ ‖v.1.1 x‖ ≤ N
    exact max_le
      ((ContinuousMap.norm_coe_le_norm _ _).trans
        ((le_max_left _ _).trans (le_add_of_nonneg_right (norm_nonneg v))))
      ((ContinuousMap.norm_coe_le_norm _ _).trans
        ((le_max_left _ _).trans (le_add_of_nonneg_left (norm_nonneg u))))
  · apply (ContinuousMap.norm_le _ hN).2
    intro x
    change ‖(u.1.2 x).prod (v.1.2 x)‖ ≤ N
    rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def]
    exact max_le
      ((ContinuousMap.norm_coe_le_norm _ _).trans
        ((le_max_right _ _).trans (le_add_of_nonneg_right (norm_nonneg v))))
      ((ContinuousMap.norm_coe_le_norm _ _).trans
        ((le_max_right _ _).trans (le_add_of_nonneg_left (norm_nonneg u))))

private noncomputable def mapSlabJet {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) (u : torusC1Submodule X) :
    torusC1Submodule Y :=
  ⟨(L.compLeftContinuous ℝ Torus2 u.1.1,
    ⟨fun x => L.comp (u.1.2 x), continuous_const.clm_comp u.1.2.continuous⟩),
    fun y => L.hasFDerivAt.comp y (u.2 y)⟩

private theorem continuous_mapSlabJet {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) : Continuous (mapSlabJet L) := by
  apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
  apply Continuous.prodMk
  · exact (L.compLeftContinuous ℝ Torus2).continuous.comp
      (continuous_fst.comp continuous_subtype_val)
  · apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_const.clm_comp (continuous_slabJetEval.snd)

private theorem systemSlabForce_zero (S : YMHSetting n 𝔤 V)
    (p : SpatialJet (OneFormVal 𝔤)) : systemSlabForce S (p, 0) = 0 := by
  apply Prod.ext
  · apply PiLp.ext
    intro i
    simp [systemSlabForce, systemSlabPolynomial]
  · simp [systemSlabForce, systemSlabPolynomial]

private theorem exists_systemSlabMild (S : YMHSetting n 𝔤 V) {T R M : ℝ} (hT : 0 ≤ T)
    (hM : 0 ≤ M) (hR : M + 1 ≤ R) {K : ℝ≥0}
    (hK : LipschitzOnWith K (systemSlabForce S) (Metric.closedBall 0 R))
    (JB : C(Icc 0 T, torusC1Submodule (OneFormVal 𝔤))) (hJB : ‖JB‖ ≤ R)
    (w : torusC1Submodule (SystemValue 𝔤 V)) (hw : ‖w‖ ≤ M)
    (hsmall : (∫ s in Ioc 0 T, ‖flatHeatSmoothing (SystemValue 𝔤 V) s‖) * ((K : ℝ) * R) < 1) :
    ∃ J : C(Icc 0 T, torusC1Submodule (SystemValue 𝔤 V)), ∀ t : Icc 0 T,
      J t = flatHeatC1 t w + slabDuhamel (SystemValue 𝔤 V) hT (slabPathForce S JB J) t := by
  have hR₁ : 1 ≤ R := by linarith
  have hR₀ : 0 ≤ R := by linarith
  have hLip (u v : C(Icc 0 T, torusC1Submodule (SystemValue 𝔤 V))) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
      ‖slabPathForce S JB u - slabPathForce S JB v‖ ≤ (K : ℝ) * ‖u - v‖ := by
    simpa only [ContinuousMap.comp_id] using
      norm_slabPathForce_comp_sub_le S JB u v (ContinuousMap.id _) hK hJB hu hv
  have hF₀ : slabPathForce S JB 0 = 0 := by
    apply ContinuousMap.ext
    intro t
    apply ContinuousMap.ext
    intro x
    rw [slabPathForce_apply, ContinuousMap.zero_apply, ContinuousMap.zero_apply]
    exact systemSlabForce_zero S ((JB t).1.1 x, (JB t).1.2 x)
  have hF (u : C(Icc 0 T, torusC1Submodule (SystemValue 𝔤 V))) (hu : ‖u‖ ≤ R) :
      ‖slabPathForce S JB u‖ ≤ (K : ℝ) * R := by
    have h := hLip u 0 hu (by simpa only [norm_zero] using hR₀)
    rw [hF₀, sub_zero, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left hu K.2)
  have hball : ‖w‖ + (∫ s in Ioc 0 T, ‖flatHeatSmoothing (SystemValue 𝔤 V) s‖) *
      ((K : ℝ) * R) ≤ R := by linarith
  let mass := ∫ s in Ioc 0 T, ‖flatHeatSmoothing (SystemValue 𝔤 V) s‖
  have hm : 0 ≤ mass := by
    apply integral_nonneg
    intro s
    change (0 : ℝ) ≤ ‖flatHeatSmoothing (SystemValue 𝔤 V) s‖
    exact norm_nonneg (flatHeatSmoothing (SystemValue 𝔤 V) s)
  have hs : (∫ s in Ioc 0 T, ‖flatHeatSmoothing (SystemValue 𝔤 V) s‖) * (K : ℝ) < 1 :=
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right K.2 hR₁) hm).trans_lt hsmall
  obtain ⟨J, _, hJ⟩ := exists_slabMild_of_contraction hT hR₀ K.2 w (slabPathForce S JB)
    hF hLip hball hs
  exact ⟨J, hJ⟩

omit [FiniteDimensional ℝ 𝔤] in
private theorem contDiffOn_slabBackground {a b : ℝ} (hab : a < b)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) =>
      (B q.1 (torusProj q.2), torusSpatialDerivative (B q.1) (torusProj q.2)))
      (Icc a b ×ˢ univ) := by
  apply hB.prodMk
  unfold torusSpatialDerivative
  refine ContDiffOn.sum fun j _ => ?_
  have hpart := contDiffOn_torusPartial_lift (f := B) hab (m := (⊤ : ℕ∞)) (by simpa using hB) j
  let _ : NormedAddCommGroup ((Fin 2 → ℝ) →L[ℝ] OneFormVal 𝔤) :=
    ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
  let _ : NormedSpace ℝ ((Fin 2 → ℝ) →L[ℝ] OneFormVal 𝔤) :=
    ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)
  let L : OneFormVal 𝔤 →L[ℝ] ((Fin 2 → ℝ) →L[ℝ] OneFormVal 𝔤) :=
    ContinuousLinearMap.smulRightL ℝ (Fin 2 → ℝ) (OneFormVal 𝔤) (ContinuousLinearMap.proj j)
  have hL : ContDiff ℝ (⊤ : ℕ∞) (fun v : OneFormVal 𝔤 => L v) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := OneFormVal 𝔤)
      (F := (Fin 2 → ℝ) →L[ℝ] OneFormVal 𝔤) L
  exact hL.comp_contDiffOn hpart

private theorem spatialDerivative_slabJet {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (J : torusC1Submodule X) (x : Torus2) : torusSpatialDerivative J.1.1 x = J.1.2 x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  rw [torusSpatialDerivative_proj (J.2 y).differentiableAt, (J.2 y).fderiv]

private theorem systemClassical_of_flatSlab (S : YMHSetting n 𝔤 V) {T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc 0 T ×ˢ univ))
    (J : ℝ → torusC1Submodule (SystemValue 𝔤 V))
    (hu : IsClassicalSolOn (fun s v x => flatLap v x + systemSlabForce S
      ((B s x, torusSpatialDerivative (B s) x), ((J s).1.1 x, (J s).1.2 x)))
      (Ioc 0 T) (fun s => (J s).1.1)) :
    let C (t : ℝ) (x : Torus2) := ((J t).1.1 x).1
    let H (t : ℝ) (x : Torus2) := ((J t).1.1 x).2
    IsClassicalSolOn (fun t ψ x => covLapCurv S S.bracket (B t) ψ x +
      deterministicConnectionForce S (B t) ψ (H t) x) (Ioc 0 T) C ∧
    IsClassicalSolOn (fun t φ x => covLap (higgsAct S) (B t) φ x +
      deterministicHiggsForce S (B t) (C t) φ x) (Ioc 0 T) H := by
  intro C H
  let P := ContinuousLinearMap.fst ℝ (OneFormVal 𝔤) V
  let Q := ContinuousLinearMap.snd ℝ (OneFormVal 𝔤) V
  have hC : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => C q.1 (torusProj q.2))
      (Ioc 0 T ×ˢ univ) := P.contDiff.comp_contDiffOn hu.1
  have hH : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => H q.1 (torusProj q.2))
      (Ioc 0 T ×ˢ univ) := Q.contDiff.comp_contDiffOn hu.1
  have heq (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
      let F := systemSlabForce S
        ((B t x, torusSpatialDerivative (B t) x), ((J t).1.1 x, (J t).1.2 x))
      covLapCurv S S.bracket (B t) (C t) x + deterministicConnectionForce S (B t) (C t) (H t) x =
        P (flatLap (J t).1.1 x + F) ∧
      covLap (higgsAct S) (B t) (H t) x + deterministicHiggsForce S (B t) (C t) (H t) x =
        Q (flatLap (J t).1.1 x + F) := by
    let b := torusFirstJet (B t)
      ((contDiff_torusLift_slice hB (Ioc_subset_Icc_self ht)).of_le (by simp))
    let c := mapSlabJet P (J t)
    let h := mapSlabJet Q (J t)
    have hpair : pairSlabJets c h = J t := torusC1_ext_value fun _ => rfl
    have hu₂ := (contDiff_torusLift_slice (f := fun s => (J s).1.1) hu.1 ht).of_le
      (show (2 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
    have hP := torusLaplacian_continuousLinearMap P hu₂ x
    have hQ := torusLaplacian_continuousLinearMap Q hu₂ x
    change flatLap (C t) x = P (flatLap (J t).1.1 x) at hP
    change flatLap (H t) x = Q (flatLap (J t).1.1 x) at hQ
    have hf := systemSlabForce_eq S b c h
      ((contDiff_torusLift_slice hB (Ioc_subset_Icc_self ht)).of_le (by simp))
      ((contDiff_torusLift_slice hC ht).of_le (by simp))
      ((contDiff_torusLift_slice hH ht).of_le (by simp)) x
    dsimp only at hf ⊢
    rw [hpair] at hf
    rw [map_add, map_add, ← hP, ← hQ]
    exact hf
  refine ⟨⟨hC, ?_⟩, ⟨hH, ?_⟩⟩
  · intro t ht x
    exact ((P.hasFDerivAt.comp_hasDerivAt t (hu.2 t ht x)).congr_deriv
      (heq t (interior_subset ht) x).1.symm)
  · intro t ht x
    exact ((Q.hasFDerivAt.comp_hasDerivAt t (hu.2 t ht x)).congr_deriv
      (heq t (interior_subset ht) x).2.symm)

private theorem isClassicalSolOn_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {L : ℝ → (Torus2 → E) → Torus2 → E} {u : ℝ → Torus2 → E}
    (hu : IsClassicalSolOn (fun s => L (a + s)) (Ioc 0 (b - a)) u) :
    IsClassicalSolOn L (Ioc a b) (fun t => u (t - a)) := by
  refine ⟨hu.1.comp (f := fun q : ℝ × (Fin 2 → ℝ) => (q.1 - a, q.2)) ?_ ?_, ?_⟩
  · exact ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contDiffOn
  · intro q hq
    exact ⟨⟨sub_pos.mpr hq.1.1, sub_le_sub_right hq.1.2 a⟩, hq.2⟩
  · intro t ht x
    rw [interior_Ioc] at ht
    have ht' : t - a ∈ interior (Ioc 0 (b - a)) := by
      rw [interior_Ioc]
      exact ⟨sub_pos.mpr ht.1, sub_lt_sub_right ht.2 a⟩
    have h := HasDerivAt.comp_sub_const t a (hu.2 (t - a) ht' x)
    change HasDerivAt (fun r => u (r - a) x) (L (a + (t - a)) (u (t - a)) x) t at h
    have he : a + (t - a) = t := by ring
    rw [he] at h
    exact h

private theorem systemClassical_of_slabMild (S : YMHSetting n 𝔤 V) {T : ℝ}
    (hT : 0 < T) (hT₁ : T ≤ 1) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc 0 T ×ˢ univ))
    (JB : C(Icc 0 T, torusC1Submodule (OneFormVal 𝔤)))
    (hJB : ∀ s : Icc 0 T, B s = (JB s).1.1)
    (w : torusC1Submodule (SystemValue 𝔤 V)) (J : C(Icc 0 T, torusC1Submodule (SystemValue 𝔤 V)))
    (hJ : ∀ t : Icc 0 T,
      J t = flatHeatC1 t w + slabDuhamel (SystemValue 𝔤 V) hT.le (slabPathForce S JB J) t) :
    let j (t : ℝ) := J (projIcc 0 T hT.le t)
    let C (t : ℝ) (x : Torus2) := ((j t).1.1 x).1
    let H (t : ℝ) (x : Torus2) := ((j t).1.1 x).2
    IsClassicalSolOn (fun t ψ x => covLapCurv S S.bracket (B t) ψ x +
      deterministicConnectionForce S (B t) ψ (H t) x) (Ioc 0 T) C ∧
    IsClassicalSolOn (fun t φ x => covLap (higgsAct S) (B t) φ x +
      deterministicHiggsForce S (B t) (C t) φ x) (Ioc 0 T) H := by
  let E := SystemValue 𝔤 V
  let P := SpatialJet (OneFormVal 𝔤) × V
  let Ψ (p : P × SpatialJet E) := systemSlabForce S (p.1.1, p.2)
  let bg (t : ℝ) (x : Torus2) : P := ((B t x, torusSpatialDerivative (B t) x), 0)
  have hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ :=
    (contDiff_systemSlabForce S).comp (contDiff_fst.fst.prodMk contDiff_snd)
  have hBg : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => bg q.1 (torusProj q.2)) (Ioc 0 T ×ˢ univ) :=
    ((contDiffOn_slabBackground hT hB).prodMk contDiffOn_const).mono
      (prod_mono Ioc_subset_Icc_self Subset.rfl)
  have hf (t : Icc 0 T) (x : Torus2) :
      slabPathForce S JB J t x = Ψ (bg t x, (J t).1.1 x, (J t).1.2 x) := by
    rw [slabPathForce_apply]
    change _ = systemSlabForce S
      ((B t x, torusSpatialDerivative (B t) x), ((J t).1.1 x, (J t).1.2 x))
    rw [hJB t, spatialDerivative_slabJet]
  have hM := isPositiveJetMild_of_slabMild hT.le hT₁ Ψ bg w J (slabPathForce S JB J) hf hJ
  have hc := isClassicalSolOn_of_positiveSlabMild hT hT₁ hΨ hBg J hM
  exact systemClassical_of_flatSlab S hB (fun t => J (projIcc 0 T hT.le t)) hc

private theorem extend_slabMild_to_window (S : YMHSetting n 𝔤 V) {a b : ℝ} (hab : a < b)
    (hlen : b - a ≤ 1) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B (a + q.1) (torusProj q.2))
      (Icc 0 (b - a) ×ˢ univ))
    (JB : C(Icc 0 (b - a), torusC1Submodule (OneFormVal 𝔤)))
    (hJB : ∀ s : Icc 0 (b - a), B (a + s) = (JB s).1.1)
    (c : torusC1Submodule (OneFormVal 𝔤)) (h : torusC1Submodule V)
    (J : C(Icc 0 (b - a), torusC1Submodule (SystemValue 𝔤 V)))
    (hJ : ∀ t : Icc 0 (b - a), J t = flatHeatC1 t (pairSlabJets c h) +
      slabDuhamel (SystemValue 𝔤 V) (sub_nonneg.mpr hab.le) (slabPathForce S JB J) t) :
    ∃ (C : ℝ → Torus2 → OneFormVal 𝔤) (H : ℝ → Torus2 → V),
      IsClassicalSolOn (fun t ψ x => covLapCurv S S.bracket (B t) ψ x +
        deterministicConnectionForce S (B t) ψ (H t) x) (Ioc a b) C ∧
      IsClassicalSolOn (fun t φ x => covLap (higgsAct S) (B t) φ x +
        deterministicHiggsForce S (B t) (C t) φ x) (Ioc a b) H ∧
      ∃ (JC : ContinuousMap (Icc a b) (torusC1Submodule (OneFormVal 𝔤)))
        (JH : ContinuousMap (Icc a b) (torusC1Submodule V)),
        (∀ t : Icc a b, C t = (JC t).1.1 ∧ H t = (JH t).1.1) ∧
        (∀ t : Icc a b, (t : ℝ) = a → JC t = c ∧ JH t = h) := by
  let k (t : ℝ) := J (projIcc 0 (b - a) (sub_nonneg.mpr hab.le) t)
  let e (t : Icc a b) := (projIcc 0 (b - a) (sub_nonneg.mpr hab.le) ((t : ℝ) - a))
  let C (t : ℝ) (x : Torus2) := ((k (t - a)).1.1 x).1
  let H (t : ℝ) (x : Torus2) := ((k (t - a)).1.1 x).2
  let P := ContinuousLinearMap.fst ℝ (OneFormVal 𝔤) V
  let Q := ContinuousLinearMap.snd ℝ (OneFormVal 𝔤) V
  have he : Continuous e := continuous_projIcc.comp (continuous_subtype_val.sub continuous_const)
  let JC : C(Icc a b, torusC1Submodule (OneFormVal 𝔤)) :=
    ⟨fun t => mapSlabJet P (J (e t)), (continuous_mapSlabJet P).comp (J.continuous.comp he)⟩
  let JH : C(Icc a b, torusC1Submodule V) :=
    ⟨fun t => mapSlabJet Q (J (e t)), (continuous_mapSlabJet Q).comp (J.continuous.comp he)⟩
  have hcl := systemClassical_of_slabMild S (sub_pos.mpr hab) hlen (B := fun t => B (a + t))
    hB JB hJB (pairSlabJets c h) J hJ
  have hC : IsClassicalSolOn (fun t ψ x => covLapCurv S S.bracket (B t) ψ x +
      deterministicConnectionForce S (B t) ψ (H t) x) (Ioc a b) C := by
    apply isClassicalSolOn_translate (u := fun t x => ((k t).1.1 x).1)
    simpa only [H, add_sub_cancel_left] using hcl.1
  have hH : IsClassicalSolOn (fun t φ x => covLap (higgsAct S) (B t) φ x +
      deterministicHiggsForce S (B t) (C t) φ x) (Ioc a b) H := by
    apply isClassicalSolOn_translate (u := fun t x => ((k t).1.1 x).2)
    simpa only [C, add_sub_cancel_left] using hcl.2
  refine ⟨C, H, hC, hH, JC, JH, fun _ => ⟨rfl, rfl⟩, ?_⟩
  intro t ht
  let t₀ : Icc 0 (b - a) := ⟨0, le_rfl, sub_nonneg.mpr hab.le⟩
  have ht₀ : e t = t₀ := by
    change projIcc 0 (b - a) (sub_nonneg.mpr hab.le) ((t : ℝ) - a) = t₀
    rw [ht, sub_self, projIcc_of_mem _ t₀.2]
  have hzero : J t₀ = pairSlabJets c h := by
    have hz := slabDuhamel_eq_rough t₀.2.2 hlen (slabPathForce S JB J) t₀
    rw [hJ t₀, hz]
    change flatHeatC1 0 (pairSlabJets c h) + roughFlatJetDuhamel _ 0 _ 0 = _
    rw [flatHeatC1_zero, roughFlatJetDuhamel, intervalIntegral.integral_same, add_zero]
  change mapSlabJet P (J (e t)) = c ∧ mapSlabJet Q (J (e t)) = h
  rw [ht₀, hzero]
  exact ⟨torusC1_ext_value (fun _ => rfl), torusC1_ext_value (fun _ => rfl)⟩

/-- Internal (L6921). Uniform local restarts for bounded first jets on a fixed positive slab.
The new solution is classical for t > a and continuous in the first-jet space at a. -/
theorem exists_deterministicSystemSol_restart_window (S : YMHSetting n 𝔤 V)
    {d T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hd : 0 < d) (hdT : d < T) (hT₁ : T ≤ 1)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc d T ×ˢ univ)) (M : ℝ) (hM : 0 ≤ M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ Ico d T,
      ∀ (cₐ : torusC1Submodule (OneFormVal 𝔤)) (hₐ : torusC1Submodule V),
      ‖cₐ‖ + ‖hₐ‖ ≤ M →
      let b := min T (a + ε)
      ∃ (C : ℝ → Torus2 → OneFormVal 𝔤) (H : ℝ → Torus2 → V),
        IsClassicalSolOn (fun t ψ x => covLapCurv S S.bracket (B t) ψ x +
          deterministicConnectionForce S (B t) ψ (H t) x) (Ioc a b) C ∧
        IsClassicalSolOn (fun t φ x => covLap (higgsAct S) (B t) φ x +
          deterministicHiggsForce S (B t) (C t) φ x) (Ioc a b) H ∧
        ∃ (JC : ContinuousMap (Icc a b) (torusC1Submodule (OneFormVal 𝔤)))
          (JH : ContinuousMap (Icc a b) (torusC1Submodule V)),
          (∀ t : Icc a b, C t = (JC t).1.1 ∧ H t = (JH t).1.1) ∧
          (∀ t : Icc a b, (t : ℝ) = a → JC t = cₐ ∧ JH t = hₐ) := by
  classical
  obtain ⟨JB, hJB⟩ := exists_torusC1Path_of_contDiffOn hdT hB
  let E := SystemValue 𝔤 V
  let R := max ‖JB‖ (M + 1)
  have hR : M + 1 ≤ R := le_max_right _ _
  obtain ⟨K, hK⟩ := (contDiff_systemSlabForce S).contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_closedBall (0 : SpatialJet (OneFormVal 𝔤) × SpatialJet E) R)
    (isCompact_closedBall _ _)
  have hs : ∀ᶠ l in 𝓝[>] (0 : ℝ),
      (∫ s in Ioc 0 l, ‖flatHeatSmoothing E s‖) * ((K : ℝ) * R) < 1 := by
    have hlim := (tendsto_integral_flatHeatSmoothing_norm (E := E)).mul_const ((K : ℝ) * R)
    rw [zero_mul] at hlim
    exact hlim.eventually (Iio_mem_nhds zero_lt_one)
  obtain ⟨δ, hδ, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro a ha cₐ hₐ hdata
  let b := min T (a + δ / 2)
  have hab : a < b := lt_min ha.2 (lt_add_of_pos_right a (half_pos hδ))
  have hbT : b ≤ T := min_le_left _ _
  have haL : a + (b - a) ≤ T := by linarith
  have hL : b - a ≤ 1 := by linarith [hd.trans_le ha.1]
  let shift := slabShift ha.1 haL
  let B₁ := JB.comp shift
  have hB₁ : ∀ t : Icc 0 (b - a), B (a + t) = (B₁ t).1.1 :=
    fun t => hJB (shift t)
  have hB₁norm : ‖B₁‖ ≤ R := by
    refine (ContinuousMap.norm_le _ (le_trans (norm_nonneg JB) (le_max_left _ _))).2 fun t => ?_
    exact (JB.norm_coe_le_norm (shift t)).trans (le_max_left _ _)
  have hBshift : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => B (a + q.1) (torusProj q.2)) (Icc 0 (b - a) ×ˢ univ) :=
    hB.comp (f := fun q : ℝ × (Fin 2 → ℝ) => (a + q.1, q.2))
      ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun q hq => ⟨(shift ⟨q.1, hq.1⟩).2, hq.2⟩)
  have hlength : b - a ∈ Ioo 0 δ := by
    refine ⟨sub_pos.mpr hab, ?_⟩
    have hb : b ≤ a + δ / 2 := min_le_right _ _
    linarith
  obtain ⟨J, hJ⟩ := exists_systemSlabMild S (sub_nonneg.mpr hab.le) hM hR hK B₁ hB₁norm
    (pairSlabJets cₐ hₐ) ((norm_pairSlabJets_le cₐ hₐ).trans hdata) (hsmall hlength)
  exact extend_slabMild_to_window S hab hL hBshift B₁ hB₁ cₐ hₐ J hJ

end Restart

end YangMillsGlobal.Proofs

end
