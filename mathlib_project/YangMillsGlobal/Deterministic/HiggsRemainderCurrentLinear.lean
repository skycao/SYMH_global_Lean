/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Deterministic.System

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import YangMillsGlobal.Deterministic.HiggsRemainderClosing
import YangMillsGlobal.Deterministic.HiggsRemainderEstimates
import YangMillsGlobal.Deterministic.LargeHiggsContinuation
import YangMillsGlobal.Deterministic.LargeHiggsTraceEstimates
import YangMillsGlobal.Deterministic.RegularLinearHiggs
import YangMillsGlobal.Deterministic.RestartEstimates
import YangMillsGlobal.Deterministic.SystemEstimates
import YangMillsGlobal.Deterministic.SystemNormTransfer
import YangMillsGlobal.Frozen.Section5.DeterministicSystemExistence
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CovariantLpContraction
import YangMillsGlobal.Heat.CovariantSchauder
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.SourceDerivativeDuhamelLpBound
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.SYMHEps.CoefficientGrowth
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel

/-! # Deterministic Higgs remainder, current and linear approximation bounds

Construct the common §5 witnesses and bound their remainder, current error, and linear
approximation as in `Yang-Mills_Global.tex`, L6780–6794, L6798–6812, and L6814–6824.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem remainderCurrent_scaled_connection {T κ r : ℝ} (hT : 0 < T)
    {G A R M K : ℝ≥0∞}
    (hM : M ≤ K * G * (ENNReal.ofReal (T ^ (1 / 2 - 2 / r)) * A ^ 2 +
      ENNReal.ofReal (T ^ (1 / 2 - κ)) * R ^ 2)) :
    ENNReal.ofReal (Real.sqrt T) * M ≤ K * G *
      (ENNReal.ofReal (T ^ (1 / 2 - 1 / r)) * A +
        ENNReal.ofReal (T ^ ((1 - κ) / 2)) * R) ^ 2 := by
  have hWeight (p : ℝ) (a : ℝ≥0∞) :
      ENNReal.ofReal (Real.sqrt T) * (ENNReal.ofReal (T ^ (1 / 2 - 2 * p)) * a ^ 2) =
        (ENNReal.ofReal (T ^ (1 / 2 - p)) * a) ^ 2 := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_pow,
      ← ENNReal.ofReal_pow (Real.rpow_nonneg hT.le _), Real.sqrt_eq_rpow,
      ← Real.rpow_add hT, pow_two (T ^ (1 / 2 - p)), ← Real.rpow_add hT]
    rw [show (1 / 2 : ℝ) + (1 / 2 - 2 * p) = (1 / 2 - p) + (1 / 2 - p) by ring1]
  refine (mul_le_mul' le_rfl hM).trans ?_
  rw [mul_left_comm _ (K * G), mul_add, show 2 / r = 2 * (1 / r) by ring1,
    hWeight, show κ = 2 * (κ / 2) by ring1, hWeight,
    show (1 - 2 * (κ / 2)) / 2 = 1 / 2 - κ / 2 by ring1]
  gcongr
  rw [add_sq]
  gcongr
  exact le_self_add

section LinearApproximation

open scoped Interval

private theorem remainderCurrent_cutoffIntegral {a t : ℝ} (hat : a < t)
    {f : ℝ → Torus2 → V}
    (hf : Continuous (fun z : Ioo a t × Torus2 => f z.1 z.2))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ s ∈ Ioo a t, ∀ x, ‖f s x‖ ≤ M) :
    ∃ F : ℝ → C(Torus2, V), IntervalIntegrable F volume a t ∧
      (∀ s ∈ Ioo a t, ⇑(F s) = f s) ∧
      (fun x => ∫ s in a..t, f s x) = ⇑(∫ s in a..t, F s) := by
  let hfC : C(Ioo a t × Torus2, V) := ⟨_, hf⟩
  let F (s : ℝ) : C(Torus2, V) := if hs : s ∈ Ioo a t then hfC.curry ⟨s, hs⟩ else 0
  have hF (s : ℝ) (hs : s ∈ Ioo a t) : ⇑(F s) = f s := by
    simp only [F, dite_eq_left hs]
    rfl
  have hFc : ContinuousOn F (Ioo a t) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hfC.curry.continuous.congr fun s => by
      ext x
      exact (congrFun (hF s s.property) x).symm
  have hI : IntervalIntegrable F volume a t := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hat.le]
    refine ⟨hFc.aestronglyMeasurable measurableSet_Ioo,
      HasFiniteIntegral.restrict_of_bounded (C := M)
        ((measure_mono Ioo_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top) ?_⟩
    refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun s hs => ?_)
    exact (ContinuousMap.norm_le _ hM).2 fun x => by simpa only [hF s hs] using hbound s hs x
  refine ⟨F, hI, hF, funext fun x => ?_⟩
  have hEval := (ContinuousMap.evalCLM ℝ x).intervalIntegral_comp_comm hI
  change (∫ s in a..t, F s x) = (∫ s in a..t, F s) x at hEval
  rw [← hEval]
  exact intervalIntegral.integral_congr_Ioo_of_le hat.le fun s hs => (congrFun (hF s hs) x).symm

private theorem remainderCurrent_cutoffNorm {a t : ℝ} (hat : a < t)
    {f : ℝ → Torus2 → V} {F : ℝ → C(Torus2, V)} (hI : IntervalIntegrable F volume a t)
    (hF : ∀ s ∈ Ioo a t, ⇑(F s) = f s)
    (hEq : (fun x => ∫ s in a..t, f s x) = ⇑(∫ s in a..t, F s))
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume a t) (hg₀ : ∀ s ∈ Ioo a t, 0 ≤ g s)
    (hNorm : ∀ s ∈ Ioo a t, eLpNorm (f s) 4 volume ≤ ENNReal.ofReal (g s)) :
    eLpNorm (fun x => ∫ s in a..t, f s x) 4 volume ≤ ENNReal.ofReal (∫ s in a..t, g s) := by
  let fourAtLeastOne : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  let L : C(Torus2, V) →L[ℝ] Lp V 4 (volume : Measure Torus2) :=
    ContinuousMap.toLp (E := V) 4 volume ℝ
  have hLp (v : C(Torus2, V)) : eLpNorm (L v) 4 volume = eLpNorm v 4 volume :=
    eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p := 4) (𝕜 := ℝ) volume v)
  have hNorm' : ‖L (∫ s in a..t, F s)‖ ≤ ∫ s in a..t, g s := by
    rw [← L.intervalIntegral_comp_comm hI]
    refine intervalIntegral.norm_integral_le_of_norm_le hat.le ?_ hg
    filter_upwards [Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)) (a := a) (b := t)] with s hs hsI
    have hsi : s ∈ Ioo a t := (Iff.of_eq hs).mpr hsI
    rw [Lp.norm_def, hLp, hF s hsi]
    exact ENNReal.toReal_le_of_le_ofReal (hg₀ s hsi) (hNorm s hsi)
  rw [hEq, ← hLp, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), ← Lp.norm_def]
  exact ENNReal.ofReal_le_ofReal hNorm'

private theorem remainderCurrent_continuous_kernelIntegral (S : YMHSetting n 𝔤 V)
    {a t T : ℝ} (ha : 0 ≤ a) (ht : t ≤ T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hp : IsCovHeatKernel (higgsAct S) T B p)
    {f : ℝ → Torus2 → V} (hf : Continuous (fun z : Ioo a t × Torus2 => f z.1 z.2)) :
    Continuous (fun z : Ioo a t × Torus2 => ∫ y, p z.1 y t z.2 (f z.1 y)) := by
  have hK : Continuous (fun z : (Ioo a t × Torus2) × Torus2 => p z.1.1 z.2 t z.1.2) := by
    apply ((IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap).prodMap
      torusProj_isOpenQuotientMap).continuous_comp_iff.mp
    let Q (z : (Ioo a t × (Fin 2 → ℝ)) × (Fin 2 → ℝ)) := ((z.1.1 : ℝ), z.2, t, z.1.2)
    have hQ : Continuous Q := (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
      |>.prodMk (continuous_snd.prodMk
        (continuous_const.prodMk (continuous_snd.comp continuous_fst)))
    exact hp.1.continuousOn.comp_continuous hQ
      (fun z => ⟨ha.trans_lt z.1.1.property.1, z.1.1.property.2, ht⟩)
  let : LocallyCompactSpace (Ioo a t) := isOpen_Ioo.locallyCompactSpace
  simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
    (μ := (volume : Measure Torus2)) (s := univ)
    (hK.clm_apply (hf.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
    isCompact_univ

private theorem remainderCurrent_linear_slice (S : YMHSetting n 𝔤 V)
    {T t U : ℝ} (ht : 0 < t) (htT : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hp : IsCovHeatKernel (higgsAct S) T B p)
    {u f : ℝ → Torus2 → V} {v : Fin 2 → ℝ → Torus2 → V} {g : ℝ → ℝ}
    (hf : ∀ {a : ℝ}, 0 < a → a < t → Continuous (fun z : Icc a t × Torus2 => f z.1 z.2))
    (hv : ∀ j, ContDiffOn ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) => v j z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hu : IsClassicalSolOn (fun s w x => covLap (higgsAct S) (B s) w x +
      ((2 : ℝ) • covD (higgsAct S) (B s) 0 (v 0 s) x +
        (2 : ℝ) • covD (higgsAct S) (B s) 1 (v 1 s) x + f s x)) (Ioc 0 T) u)
    (hu₀ : Tendsto (fun a => eLpNorm (u a) 4 volume) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hg : IntervalIntegrable g volume 0 t) (hg₀ : ∀ a ∈ Ioo 0 t, 0 ≤ g a)
    (hfg : ∀ a ∈ Ioo 0 t, eLpNorm (f a) 4 volume ≤ ENNReal.ofReal (g a))
    (hTransport : ∀ j : Fin 2, ∃ Φ : Lp V 4 (volume : Measure Torus2),
      ENNReal.ofReal ‖Φ‖ ≤ ENNReal.ofReal U ∧
      Tendsto (fun a => eLpNorm (fun x =>
        (∫ s in a..t, ∫ y, p s y t x (covD (higgsAct S) (B s) j (v j s) y)) - Φ x) 4 volume)
        (𝓝[>] 0) (𝓝 0)) :
    eLpNorm (u t) 4 volume ≤ 4 * ENNReal.ofReal U + ENNReal.ofReal (∫ s in 0..t, g s) := by
  obtain ⟨Φ₀, hΦ₀, hLim₀⟩ := hTransport 0
  obtain ⟨Φ₁, hΦ₁, hLim₁⟩ := hTransport 1
  -- Let the positive starting slice tend to zero only after estimating the cutoff solution.
  let d (j : Fin 2) (s : ℝ) := covD (higgsAct S) (B s) j (v j s)
  let I (j : Fin 2) (a : ℝ) (x : Torus2) := ∫ s in a..t, ∫ y, p s y t x (d j s y)
  let E (a : ℝ) := eLpNorm (fun x => I 0 a x - Φ₀ x) 4 volume +
    eLpNorm (fun x => I 1 a x - Φ₁ x) 4 volume
  have hE : Tendsto E (𝓝[>] 0) (𝓝 0) := by
    simpa only [E, I, d, zero_add] using hLim₀.add hLim₁
  have hLimit : Tendsto (fun a => eLpNorm (u a) 4 volume +
      (2 * E a + (4 * ENNReal.ofReal U + ENNReal.ofReal (∫ s in 0..t, g s))))
      (𝓝[>] 0) (𝓝 (4 * ENNReal.ofReal U + ENNReal.ofReal (∫ s in 0..t, g s))) := by
    simpa only [zero_add, mul_zero] using
      hu₀.add ((ENNReal.Tendsto.const_mul hE (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ⊤))).add
        tendsto_const_nhds)
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hLimit ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with a ha
  have hSub : Icc a t ⊆ Ioc 0 T := fun _ hs => ⟨ha.1.trans_le hs.1, hs.2.trans htT⟩
  have hFc := hf ha.1 ha.2
  have hD (j : Fin 2) : Continuous (fun z : Icc a t × Torus2 => d j z.1 z.2) :=
    continuous_torusLift_slab
      (contDiffOn_covD_torusLift (higgsAct S) ha.2 (m := 0)
        ((hB.1.mono (prod_mono_left hSub)).of_le (by simp))
        ((hv j).mono (prod_mono_left hSub)) j).continuousOn
  let F (s : ℝ) (x : Torus2) := (2 : ℝ) • d 0 s x + (2 : ℝ) • d 1 s x + f s x
  have hF : ContinuousOn (fun z : ℝ × Torus2 => F z.1 z.2) (Icc a t ×ˢ univ) := by
    have hc := ((hD 0).const_smul (2 : ℝ)).add ((hD 1).const_smul (2 : ℝ)) |>.add hFc
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    exact hc.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk
      (fun z : Icc a t ×ˢ (univ : Set Torus2) => z.property.1) |>.prodMk
        (continuous_snd.comp continuous_subtype_val))
  have hu' : IsClassicalSolOn (fun s w x => covLap (higgsAct S) (B s) w x + F s x) (Icc a t) u :=
    ⟨hu.1.mono (prod_mono_left hSub), fun s hs => hu.2 s (interior_mono hSub hs)⟩
  let Frow (s : ℝ) (x : Torus2) := ∫ y, p s y t x (f s y)
  have hFrow : Continuous (fun z : Ioo a t × Torus2 => Frow z.1 z.2) :=
    remainderCurrent_continuous_kernelIntegral S ha.1.le htT hp
      (hFc.comp ((continuous_subtype_val.subtype_mk (fun z : Ioo a t =>
        Ioo_subset_Icc_self z.property)).prodMap continuous_id))
  obtain ⟨M, hM₀, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc a t, ∀ x, ‖f s x‖ ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hFc.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun s hs x =>
      (hM (⟨s, hs⟩, x) trivial).trans (le_max_left _ _)⟩
  let fs (s : ℝ) (hs : s ∈ Icc a t) : C(Torus2, V) :=
    ⟨f s, hFc.comp ((continuous_const (y := (⟨s, hs⟩ : Icc a t))).prodMk continuous_id)⟩
  have hFbound (s : ℝ) (hs : s ∈ Ioo a t) (x : Torus2) : ‖Frow s x‖ ≤ M :=
    (integrable_and_norm_integral_covHeatKernel_apply_le S (higgsAct S) S.inner_rhoStar_left
      hB hp (ha.1.trans hs.1) hs.2 htT (fs s (Ioo_subset_Icc_self hs)) x).2.trans
      ((ContinuousMap.norm_le _ hM₀).2 (hM s (Ioo_subset_Icc_self hs)))
  obtain ⟨G, hGI, hG, hGEq⟩ := remainderCurrent_cutoffIntegral ha.2 hFrow hM₀ hFbound
  have hgI := hg.mono_set (by
    rw [uIcc_of_le ha.2.le, uIcc_of_le ht.le]
    exact Icc_subset_Icc_left ha.1.le)
  have hGnorm := remainderCurrent_cutoffNorm ha.2 hGI hG hGEq hgI
    (fun s hs => hg₀ s ⟨ha.1.trans hs.1, hs.2⟩) (fun s hs =>
      (eLpNorm_integral_covHeatKernel_apply_le S (higgsAct S) S.inner_rhoStar_left hB hp
        (ha.1.trans hs.1) hs.2 htT (fs s (Ioo_subset_Icc_self hs))
        (by norm_num : (1 : ℝ≥0∞) ≤ 4)).trans (hfg s ⟨ha.1.trans hs.1, hs.2⟩))
  have hGle : (∫ s in a..t, g s) ≤ ∫ s in 0..t, g s :=
    intervalIntegral.integral_mono_interval ha.1.le ha.2.le le_rfl (by
      rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)))]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact hg₀ s hs) hg
  have hIC (j : Fin 2) : ∃ Q : ℝ → C(Torus2, V), IntervalIntegrable Q volume a t ∧
      (∀ s ∈ Ioo a t, ∀ x, Q s x = ∫ y, p s y t x (d j s y)) := by
    obtain ⟨hJ, N, hN, hJb⟩ := continuous_and_bounded_integral_covHeatKernel_sourceDerivative
      (higgsAct S) S.inner_rhoStar_left ha.1.le ha.2 htT
      (hB.1.mono (prod_mono_left hSub)) ((hv j).mono (prod_mono_left hSub)) hp j
    obtain ⟨Q, hQI, hQ, _⟩ := remainderCurrent_cutoffIntegral ha.2 hJ hN hJb
    exact ⟨Q, hQI, fun s hs x => congrFun (hQ s hs) x⟩
  obtain ⟨D₀, hD₀I, hD₀⟩ := hIC 0
  obtain ⟨D₁, hD₁I, hD₁⟩ := hIC 1
  let uₐ : C(Torus2, V) := ⟨u a, torusProj_isOpenQuotientMap.continuous_comp_iff.mp
    (contDiff_torusLift_slice hu.1 ⟨ha.1, ha.2.le.trans htT⟩).continuous⟩
  let J (x : Torus2) := ∫ y, p a y t x (u a y)
  have hJle : eLpNorm J 4 volume ≤ eLpNorm (u a) 4 volume :=
    eLpNorm_integral_covHeatKernel_apply_le S (higgsAct S) S.inner_rhoStar_left hB hp
      ha.1 ha.2 htT uₐ (by norm_num)
  have hRep : u t = J + ((2 : ℝ) • I 0 a + (2 : ℝ) • I 1 a + ⇑(∫ s in a..t, G s)) := by
    funext x
    rw [eq_integral_isCovHeatKernel_add_duhamel_of_isClassicalSolOn_act
      S (higgsAct S) S.inner_rhoStar_left hB hp ha.1 ha.2 htT hF hu' x]
    simp only [Pi.add_apply, Pi.smul_apply, J]
    have hInt (j : Fin 2) (s : ℝ) (hs : s ∈ Ioo a t) :
        Integrable (fun y => p s y t x (d j s y)) volume :=
      (integrable_and_norm_integral_covHeatKernel_apply_le S (higgsAct S) S.inner_rhoStar_left
        hB hp (ha.1.trans hs.1) hs.2 htT
        (⟨d j s, (hD j).comp (continuous_const (y :=
          (⟨s, Ioo_subset_Icc_self hs⟩ : Icc a t)) |>.prodMk continuous_id)⟩) x).1
    have hEq (s : ℝ) (hs : s ∈ Ioo a t) :
        (∫ y, p s y t x (F s y)) = (2 : ℝ) • D₀ s x + (2 : ℝ) • D₁ s x + G s x := by
      simp only [F, map_add, map_smul]
      have hfi : Integrable (fun y => p s y t x (f s y)) volume :=
        (integrable_and_norm_integral_covHeatKernel_apply_le S (higgsAct S)
        S.inner_rhoStar_left hB hp (ha.1.trans hs.1) hs.2 htT (fs s (Ioo_subset_Icc_self hs)) x).1
      have hi (j : Fin 2) : Integrable (fun y => (2 : ℝ) • p s y t x (d j s y)) volume :=
        Integrable.smul (2 : ℝ) (hInt j s hs)
      have hAdd := integral_add ((hi 0).add (hi 1)) hfi
      simp only [Pi.add_apply] at hAdd
      rw [hAdd, integral_add (hi 0) (hi 1),
        integral_smul, integral_smul, hD₀ s hs x, hD₁ s hs x, congrFun (hG s hs) x]
    rw [intervalIntegral.integral_congr_Ioo_of_le ha.2.le hEq]
    have hEval (Q : ℝ → C(Torus2, V)) (hQI : IntervalIntegrable Q volume a t) :
        IntervalIntegrable (fun s => Q s x) volume a t ∧
        (∫ s in a..t, Q s x) = (∫ s in a..t, Q s) x := by
      let ev : C(Torus2, V) →L[ℝ] V := ContinuousMap.evalCLM ℝ x
      exact ⟨⟨ev.integrable_comp hQI.1, ev.integrable_comp hQI.2⟩,
        ev.intervalIntegral_comp_comm hQI⟩
    obtain ⟨hi₀, _⟩ := hEval D₀ hD₀I
    obtain ⟨hi₁, _⟩ := hEval D₁ hD₁I
    obtain ⟨hiG, heG⟩ := hEval G hGI
    have hi₀' : IntervalIntegrable (fun s => (2 : ℝ) • D₀ s x) volume a t := hi₀.smul (2 : ℝ)
    have hi₁' : IntervalIntegrable (fun s => (2 : ℝ) • D₁ s x) volume a t := hi₁.smul (2 : ℝ)
    rw [intervalIntegral.integral_add (hi₀'.add hi₁') hiG, intervalIntegral.integral_add hi₀' hi₁',
      intervalIntegral.integral_smul, intervalIntegral.integral_smul, heG]
    rw [intervalIntegral.integral_congr_Ioo_of_le ha.2.le (hD₀ · · x),
      intervalIntegral.integral_congr_Ioo_of_le ha.2.le (hD₁ · · x)]
  have hFour : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  have hTriangle (f g : Torus2 → V) := eLpNorm_add_le (μ := volume) (f := f) (g := g) hFour
  have hDN (j : Fin 2) (Φ : Lp V 4 (volume : Measure Torus2))
      (hΦ : ENNReal.ofReal ‖Φ‖ ≤ ENNReal.ofReal U) :
      eLpNorm ((2 : ℝ) • I j a) 4 volume ≤
        2 * (eLpNorm (I j a - ⇑Φ) 4 volume + ENNReal.ofReal U) := by
    have he : eLpNorm (⇑Φ) 4 volume ≤ ENNReal.ofReal U := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)] at hΦ
      exact hΦ
    have h := (hTriangle (I j a - ⇑Φ) Φ).trans (add_le_add le_rfl he)
    rw [sub_add_cancel] at h
    rw [eLpNorm_const_smul]
    norm_num [← ofReal_norm]
    exact mul_le_mul' le_rfl h
  rw [hRep]
  calc
    _ ≤ eLpNorm J 4 volume + (eLpNorm ((2 : ℝ) • I 0 a) 4 volume +
          eLpNorm ((2 : ℝ) • I 1 a) 4 volume + eLpNorm (⇑(∫ s in a..t, G s)) 4 volume) :=
      (hTriangle _ _).trans (add_le_add le_rfl ((hTriangle _ _).trans
        (add_le_add (hTriangle _ _) le_rfl)))
    _ ≤ eLpNorm (u a) 4 volume +
        (2 * (eLpNorm (I 0 a - ⇑Φ₀) 4 volume + ENNReal.ofReal U) +
          2 * (eLpNorm (I 1 a - ⇑Φ₁) 4 volume + ENNReal.ofReal U) +
          ENNReal.ofReal (∫ s in 0..t, g s)) := by
      rw [hGEq] at hGnorm
      exact add_le_add hJle (add_le_add (add_le_add (hDN 0 Φ₀ hΦ₀) (hDN 1 Φ₁ hΦ₁))
        (hGnorm.trans (ENNReal.ofReal_le_ofReal hGle)))
    _ = _ := by dsimp only [E]; simp only [← Pi.sub_apply]; ring1

private theorem remainderCurrent_trace_four {r T : ℝ} (hr : 4 ≤ r) (hT : 0 < T)
    {h L : ℝ → Torus2 → V} {h₀ : Torus2 → V}
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => h z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hL : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => L z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) (hh₀ : HasLpInitialTrace r T h h₀) (hL₀ : HasLpInitialTrace r T L h₀) :
    Tendsto (fun s => eLpNorm ((h - L) s) 4 volume) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hp : (4 : ℝ≥0∞) ≤ ENNReal.ofReal r := by exact_mod_cast ENNReal.ofReal_le_ofReal hr
  let c := (volume (univ : Set Torus2)) ^ (1 / (4 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal r).toReal)
  have hc : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg
    (sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num)
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hp))) (measure_ne_top _ _)
  have hNear : Ioo (0 : ℝ) T ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hT
  have hFilter : 𝓝[>] (0 : ℝ) ≤ 𝓝[Ioc 0 T] 0 :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (mem_of_superset hNear Ioo_subset_Ioc_self))
  have hlim := ENNReal.Tendsto.mul_const ((hh₀.2.add hL₀.2).mono_left hFilter) (Or.inr hc)
  simp only [zero_add, zero_mul] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Ioo_mem_nhdsGT hT] with s hs
  have hsCont : Continuous ((h - L) s) := torusProj_isOpenQuotientMap.continuous_comp_iff.mp
    (contDiff_torusLift_slice (hh.sub hL) (Ioo_subset_Ioc_self hs)).continuous
  have hsm := hsCont.aestronglyMeasurable (μ := volume)
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hsm).trans (mul_le_mul' ?_ le_rfl)
  have he : (h - L) s = (h s - h₀) - (L s - h₀) := by
    simp only [Pi.sub_apply, sub_sub_sub_cancel_right]
  rw [he]
  exact eLpNorm_sub_le ((by norm_num : (1 : ℝ≥0∞) ≤ 4).trans hp)

private theorem remainderCurrent_l4_mul_le {f v : Torus2 → V} (hf : Continuous f)
    {k : ℝ} (hk : 0 ≤ k) (hle : ∀ x, ‖f x‖ ≤ k * ‖v x‖) :
    eLpNorm f 4 volume ≤ ENNReal.ofReal k * eLpNorm v 4 volume := by
  have h := eLpNorm_mono (p := 4) (μ := volume) hf.aestronglyMeasurable (g := k • v) (fun x => by
    simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hk] using hle x)
  simpa only [eLpNorm_const_smul, ← ofReal_norm k, Real.norm_of_nonneg hk] using h

private theorem remainderCurrent_integral_rpow_le {T t q : ℝ} (ht : 0 < t) (htT : t ≤ T)
    (hq : -1 < q) : (∫ s in (0 : ℝ)..t, s ^ q) ≤ T ^ (q + 1) / (q + 1) := by
  have hq' : 0 < q + 1 := by linarith
  rw [integral_rpow (Or.inl hq), Real.zero_rpow hq'.ne', sub_zero]
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow ht.le htT hq'.le) hq'.le

private theorem exists_remainderCurrent_linear_bound (S : YMHSetting n 𝔤 V) {r : ℝ} (hr : 4 ≤ r) :
    ∃ K : ℝ, 0 < K ∧ ∀ {T : ℝ}, 0 < T → T ≤ 1 →
      ∀ {B C : ℝ → Torus2 → OneFormVal 𝔤} {h Lreg : ℝ → Torus2 → V} {h₀ : Torus2 → V},
      IsYMFlowOn S (Ioc 0 T) B →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => C z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ) →
      IsLargeHiggs S r T B C h₀ h → IsRegularLinearHiggs S r T B h₀ Lreg →
      let X := curvNorm S B (fun t => curvature S (B t)) 0 T 1
      let M := deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C
      X < ⊤ → M < ⊤ →
      weightedDerivativeMixedNorm (higgsAct S) B T ⊤ 4 (fun _ => 1) (h - Lreg) 0 ≤
        ENNReal.ofReal K * (1 + X) *
          (ENNReal.ofReal (Real.sqrt T) * M + (ENNReal.ofReal (Real.sqrt T) * M) ^ 2 +
            (ENNReal.ofReal (T ^ (1 / 2 - 1 / r)) * eLpNorm h₀ (ENNReal.ofReal r) volume) ^ 2) *
          eLpNorm h₀ 4 volume := by
  obtain ⟨k, hk, hTransport⟩ := exists_eLpNorm_four_regularHiggs_transport_le S
  obtain ⟨kₕ, hkₕ, hBounds⟩ := exists_largeHiggs_bounds_of_lp_trace S (by linarith : 2 ≤ r)
  let ρ := symhRhoConst S
  have hρ : 0 ≤ ρ := symhRhoConst_nonneg S
  let K := 1 + (4 * k * ρ + 8 * ρ) + 2 * ρ ^ 2 + 2 * kₕ ^ 2
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro T hT hT₁ B C h L h₀ hB hC hh hL X M hX hM
  let m := M.toReal
  let A := (eLpNorm h₀ (ENNReal.ofReal r) volume).toReal
  let N := (eLpNorm h₀ 4 volume).toReal
  let Y := 1 + X.toReal
  have hY : 1 ≤ Y := le_add_of_nonneg_right ENNReal.toReal_nonneg
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have h₀four := hh.2.1.mono_exponent (show (4 : ℝ≥0∞) ≤ ENNReal.ofReal r by
    exact_mod_cast ENNReal.ofReal_le_ofReal hr)
  have hcastN : ENNReal.ofReal N = eLpNorm h₀ 4 volume :=
    ENNReal.ofReal_toReal h₀four.eLpNorm_ne_top
  obtain ⟨hContract, hPoint, _, _⟩ := hBounds hT hT₁ (B := B) (C := C) (by
    intro b hb
    simp only [mem_insert_iff, mem_singleton_iff] at hb
    rcases hb with rfl | rfl
    · exact hB.1
    · exact hC) hh
  have hContract' (s : ℝ) (hs : s ∈ Ioc 0 T) : eLpNorm (h s) 4 volume ≤ ENNReal.ofReal N :=
    hcastN.symm ▸ hContract 4 (by norm_num) h₀four s hs
  have hPoint' (s : ℝ) (hs : s ∈ Ioc 0 T) (x : Torus2) :
      ‖h s x‖ ≤ kₕ * A * s ^ (-(1 / r)) := by
    have h := hPoint s hs x
    rw [← ENNReal.ofReal_toReal hh.2.1.eLpNorm_ne_top, ← ENNReal.ofReal_mul hkₕ.le] at h
    have hp := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hkₕ.le hA)).mp h
    rw [Real.rpow_neg hs.1.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hs.1 _)).2 (by rwa [mul_comm])
  let act := higgsAct S
  let v (j : Fin 2) (s : ℝ) (x : Torus2) := S.ρStar (C s x j) (h s x)
  let cD (j : Fin 2) (s : ℝ) := covD (oneFormAct S.bracket) (B s) j (C s)
  let f (s : ℝ) (x : Torus2) :=
    (∑ j : Fin 2, ((-2 : ℝ) • S.ρStar (cD j s x j) (h s x) + S.ρStar (C s x j) (v j s x))) -
      higgsCube (h s x)
  let u := h - L
  have hComp (j : Fin 2) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => C z.1 (torusProj z.2) j)
        (Ioc 0 T ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp_contDiffOn hC
  have hActCont {m : ℕ∞ω} {I : Set (ℝ × (Fin 2 → ℝ))}
      {l : ℝ × (Fin 2 → ℝ) → 𝔤} {w : ℝ × (Fin 2 → ℝ) → V}
      (hl : ContDiffOn ℝ m l I) (hw : ContDiffOn ℝ m w I) :
      ContDiffOn ℝ m (fun z => S.ρStar (l z) (w z)) I :=
    (act.toContinuousBilinearMap.contDiff.comp_contDiffOn hl).clm_apply hw
  have hv (j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => v j z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ) :=
    hActCont (hComp j) hh.1.1
  have hFc {a t : ℝ} (ha : 0 < a) (hat : a < t) (ht : t ≤ T) :
      Continuous (fun z : Icc a t × Torus2 => f z.1 z.2) := by
    have hsub : Icc a t ⊆ Ioc 0 T := fun _ hs => ⟨ha.trans_le hs.1, hs.2.trans ht⟩
    have hsub' := prod_mono_left (t := (univ : Set (Fin 2 → ℝ))) hsub
    have hu := (hh.1.1.mono hsub').of_le (show (0 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
    apply continuous_torusLift_slab (f := f)
    have hs (j : Fin 2) :
        ContDiffOn ℝ 0 (fun z : ℝ × (Fin 2 → ℝ) =>
          (-2 : ℝ) • S.ρStar (cD j z.1 (torusProj z.2) j) (h z.1 (torusProj z.2)) +
            S.ρStar (C z.1 (torusProj z.2) j) (v j z.1 (torusProj z.2))) (Icc a t ×ˢ univ) := by
      have hd := contDiffOn_covD_torusLift (oneFormAct S.bracket) hat (m := 0)
        ((hB.1.mono hsub').of_le (by simp)) ((hC.mono hsub').of_le (by simp)) j
      have hc := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp_contDiffOn hd
      exact ((hActCont hc hu).const_smul (-2 : ℝ)).add
        (hActCont ((hComp j).mono hsub' |>.of_le (by simp)) ((hv j).mono hsub' |>.of_le (by simp)))
    simpa only [f, Fin.sum_univ_two, higgsCube, ← real_inner_self_eq_norm_sq, Pi.smul_apply'] using
      (((hs 0).add (hs 1)).sub ((hu.inner ℝ hu).smul hu)).continuousOn
  have hu : IsClassicalSolOn (fun s w x => covLap act (B s) w x +
      ((2 : ℝ) • covD act (B s) 0 (v 0 s) x + (2 : ℝ) • covD act (B s) 1 (v 1 s) x + f s x))
      (Ioc 0 T) u := by
    refine ⟨hh.1.1.sub hL.1.1, fun s hs x => ?_⟩
    have hsi := interior_subset hs
    have hBs := contDiff_torusLift_slice hB.1 hsi
    have hCs := contDiff_torusLift_slice hC hsi
    have hhs := contDiff_torusLift_slice hh.1.1 hsi
    have hLs := contDiff_torusLift_slice hL.1.1 hsi
    have hCoord (j : Fin 2) : covD S.bracket (B s) j (fun y => C s y j) x = cD j s x j := by
      obtain ⟨y, rfl⟩ := torusProj_surjective x
      let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
      have hdiff := hCs.differentiable (by simp) y
      have hp := P.hasFDerivAt.comp y hdiff.hasFDerivAt
      change HasFDerivAt ((fun z => C s z j) ∘ torusProj) _ y at hp
      change torusPartial j (fun z => C s z j) (torusProj y) + _ =
        torusPartial j (C s) (torusProj y) j + _
      rw [torusPartial_torusProj hdiff, torusPartial_torusProj hp.differentiableAt, hp.fderiv]
      rfl
    have hd (j : Fin 2) : covD act (B s) j (v j s) x =
        S.ρStar (cD j s x j) (h s x) + S.ρStar (C s x j) (covD act (B s) j (h s) x) := by
      have hCj := contDiff_torusLift_slice (f := fun t y => C t y j) (hComp j) hsi
      have he := covD_act_apply S act S.ρStar_act (B s) (hCj.differentiable (by simp))
        (hhs.differentiable (by simp)) j x
      rw [hCoord j] at he
      exact he
    have hhD : HasDerivAt (fun r => h r x)
        (deterministicHiggsOperator S (B s) (C s) (h s) x - higgsCube (h s x)) s := hh.1.2 s hs x
    rw [deterministicHiggsOperator_sub_higgsCube_eq S (hBs.of_le (by simp))
      (hCs.of_le (by simp)) (hhs.of_le (by simp)), deterministicHiggsForce_eq_perturbation_sub_cube]
      at hhD
    change HasDerivAt (fun r => h r x - L r x) (_ + _) s
    convert hhD.sub (hL.1.2 s hs x) using 1
    change covLap act (B s) (h s - L s) x + _ = _
    rw [covLap_sub_of_contDiff act (hBs.of_le (by simp))
      (hhs.of_le (by simp)) (hLs.of_le (by simp))]
    rw [hd 0, hd 1]
    simp only [f, cD, v, deterministicHiggsPerturbation, Fin.sum_univ_two, smul_add, neg_smul,
      Pi.sub_apply, act]
    abel
  have hu₀ := remainderCurrent_trace_four hr hT hh.1.1 hL.1.1 hh.2 hL.2
  have hJets := (deterministicContinuityNorm_compare_pointwise_jets (oneFormAct S.bracket)
    hT hB.1 hC (a := 0)).1
  have hJet (j : Fin 3) (s : ℝ) (hs : s ∈ Ioc 0 T) (x : Torus2) :
      s ^ ((((j : ℕ) : ℝ) + 0) / 2) *
        deterministicForceJetSize (oneFormAct S.bracket) (B s) (C s) x j ≤ m := by
    have hle := (le_iSup_of_le j (le_iSup_of_le s (le_iSup_of_le hs
      (le_iSup (fun y => ENNReal.ofReal (s ^ ((((j : ℕ) : ℝ) + 0) / 2) *
        deterministicForceJetSize (oneFormAct S.bracket) (B s) (C s) y j)) x)))).trans hJets
    exact (ENNReal.ofReal_le_ofReal_iff hm).mp (hle.trans_eq (ENNReal.ofReal_toReal hM.ne).symm)
  have hValue (s : ℝ) (hs : s ∈ Ioc 0 T) (x : Torus2) (j : Fin 2) : ‖C s x j‖ ≤ m := by
    refine (PiLp.norm_apply_le _ j).trans ?_
    simpa [deterministicForceJetSize, covariantDerivativeWords, covariantDerivativeWord] using
      hJet 0 s hs x
  have hDer (s : ℝ) (hs : s ∈ Ioc 0 T) (x : Torus2) (j : Fin 2) :
      ‖cD j s x j‖ ≤ m * s ^ (-(1 / 2 : ℝ)) := by
    have hi : s ^ (1 / 2 : ℝ) * ‖cD j s x j‖ ≤ m := by
      have hnon := Real.rpow_nonneg hs.1.le (1 / 2)
      refine (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (cD j s x) j) hnon).trans ?_
      have h' : s ^ (1 / 2 : ℝ) * (‖cD 0 s x‖ + ‖cD 1 s x‖) ≤ m := by
        simpa [cD, deterministicForceJetSize, covariantDerivativeWords, covariantDerivativeWord]
          using hJet 1 s hs x
      refine (mul_le_mul_of_nonneg_left ?_ hnon).trans h'
      fin_cases j
      · exact le_add_of_nonneg_right (norm_nonneg _)
      · exact le_add_of_nonneg_left (norm_nonneg _)
    rw [Real.rpow_neg hs.1.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hs.1 _)).2 (by rwa [mul_comm])
  let q := -(2 / r)
  let coef (s : ℝ) := 4 * ρ * m * s ^ (-(1 / 2 : ℝ)) + 2 * ρ ^ 2 * m ^ 2 +
    kₕ ^ 2 * A ^ 2 * s ^ q
  let g (s : ℝ) := coef s * N
  have hCoef (s : ℝ) (hs : 0 ≤ s) : 0 ≤ coef s := by dsimp only [coef]; positivity
  have hfNorm (s : ℝ) (hs : s ∈ Ioc 0 T) (x : Torus2) : ‖f s x‖ ≤ coef s * ‖h s x‖ := by
    have hTerms (j : Fin 2) :
        ‖(-2 : ℝ) • S.ρStar (cD j s x j) (h s x) + S.ρStar (C s x j) (v j s x)‖ ≤
          (2 * ρ * (m * s ^ (-(1 / 2 : ℝ))) + ρ ^ 2 * m ^ 2) * ‖h s x‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, show ‖(-2 : ℝ)‖ = 2 by norm_num [Real.norm_eq_abs] ]
      calc
        _ ≤ 2 * (ρ * (m * s ^ (-(1 / 2 : ℝ))) * ‖h s x‖) + (ρ * ρ * m * m * ‖h s x‖) := by
          refine add_le_add
            (mul_le_mul_of_nonneg_left ((norm_symhRhoStar_le S _ _).trans ?_) (by norm_num))
            ((norm_symhRhoStar_rhoStar_le S _ _ _).trans ?_)
          · gcongr; exact hDer s hs x j
          · gcongr <;> exact hValue s hs x j
        _ = _ := by ring1
    have hCube : ‖higgsCube (h s x)‖ ≤ (kₕ ^ 2 * A ^ 2 * s ^ q) * ‖h s x‖ := by
      rw [higgsCube, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
      calc
        _ ≤ (kₕ * A * s ^ (-(1 / r))) ^ 2 * ‖h s x‖ := by gcongr; exact hPoint' s hs x
        _ = _ := by
          dsimp only [q]
          rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hs.1.le]
          congr 2
          push_cast
          congr 1
          ring1
    simp only [f, Fin.sum_univ_two]
    refine (norm_sub_le _ _).trans ?_
    have hSum := (norm_add_le _ _).trans (add_le_add (hTerms 0) (hTerms 1))
    refine (add_le_add hSum hCube).trans_eq ?_
    dsimp only [coef]
    ring1
  have hq : -1 < q := by
    dsimp only [q]
    have he := (div_le_iff₀ (show 0 < r by linarith)).2 (show (2 : ℝ) ≤ 1 / 2 * r by linarith)
    linarith
  have hq' : 1 / 2 ≤ q + 1 := by
    dsimp only [q]
    have he := (div_le_iff₀ (show 0 < r by linarith)).2 (show (2 : ℝ) ≤ 1 / 2 * r by linarith)
    linarith
  have hFourBound (t : ℝ) (ht : t ∈ Ioc 0 T) : eLpNorm (u t) 4 volume ≤
      ENNReal.ofReal (K * Y * (Real.sqrt T * m + (Real.sqrt T * m) ^ 2 +
        (T ^ (1 / 2 - 1 / r) * A) ^ 2) * N) := by
    obtain ⟨p, hp⟩ := (existsUnique_isCovHeatKernel_of_liftedEvolution S hT hB).1
    let U := k * (ρ * m * N) * Real.sqrt t * Y
    have hYcast : ENNReal.ofReal Y = 1 + X := by
      rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
        ENNReal.ofReal_toReal hX.ne]
    have hTransport' (j : Fin 2) := hTransport ht.1 ht.2 (ht.2.trans hT₁) hB hp j
      (by positivity : 0 ≤ ρ * m * N) ((hv j).of_le (by simp) |>.mono
        (prod_mono_left (Ioc_subset_Ioc_right ht.2))) (by
      intro s hs
      have hs' : s ∈ Ioc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
      have hvC := torusProj_isOpenQuotientMap.continuous_comp_iff.mp
        (contDiff_torusLift_slice (hv j) hs').continuous
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ ρ * m)]
      refine (remainderCurrent_l4_mul_le hvC (by positivity : 0 ≤ ρ * m) (fun x => ?_)).trans
        (mul_le_mul' le_rfl (hContract' s hs'))
      exact (norm_symhRhoStar_le S _ _).trans (by gcongr; exact hValue s hs' x j)) hX
    have hg₁ := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
      (r := -(1 / 2 : ℝ)) (by norm_num)).const_mul (4 * ρ * m)
    have hg₂ : IntervalIntegrable (fun _ : ℝ => 2 * ρ ^ 2 * m ^ 2) volume 0 t :=
      intervalIntegrable_const
    have hg₃ := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) hq).const_mul
      (kₕ ^ 2 * A ^ 2)
    have hg : IntervalIntegrable g volume 0 t := ((hg₁.add hg₂).add hg₃).mul_const N
    have hfg (s : ℝ) (hs : s ∈ Ioo 0 t) : eLpNorm (f s) 4 volume ≤ ENNReal.ofReal (g s) := by
      have hs' : s ∈ Ioc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
      have hfc := (hFc (half_pos hs.1) (half_lt_self hs.1) (hs.2.le.trans ht.2)).comp
        ((continuous_const (y := (⟨s, ⟨(half_lt_self hs.1).le, le_rfl⟩⟩ : Icc (s / 2) s))).prodMk
          continuous_id)
      rw [show g s = coef s * N from rfl, ENNReal.ofReal_mul (hCoef s hs.1.le)]
      exact (remainderCurrent_l4_mul_le hfc (hCoef s hs.1.le) (hfNorm s hs')).trans
        (mul_le_mul' le_rfl (hContract' s hs'))
    refine (remainderCurrent_linear_slice S ht.1 ht.2 hB hp (fun ha hat => hFc ha hat ht.2)
      (fun j => (hv j).of_le (by simp)) hu hu₀ hg (fun s hs => mul_nonneg (hCoef s hs.1.le) hN)
      hfg (U := U) (fun j => ?_)).trans ?_
    · obtain ⟨Φ, _, hn, hl⟩ := hTransport' j
      refine ⟨Φ, hn.trans_eq ?_, hl⟩
      rw [← hYcast, ← ENNReal.ofReal_mul (by positivity)]
    · have hPow₁ := remainderCurrent_integral_rpow_le ht.1 ht.2 (q := -(1 / 2 : ℝ)) (by norm_num)
      rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at hPow₁
      have hPow₃ := remainderCurrent_integral_rpow_le ht.1 ht.2 hq
      have hPow₃' : (∫ s in 0..t, s ^ q) ≤ 2 * T ^ (q + 1) := hPow₃.trans
        ((div_le_iff₀ (show 0 < q + 1 by linarith)).2 (by
          nlinarith [mul_nonneg (Real.rpow_nonneg hT.le (q + 1)) (sub_nonneg.mpr hq')]))
      have hTimePow : T ^ (q + 1) = (T ^ (1 / 2 - 1 / r)) ^ 2 := by
        rw [← Real.rpow_mul_natCast hT.le]
        congr 1
        dsimp only [q]
        push_cast
        ring1
      have hInt : (∫ s in 0..t, g s) ≤ (8 * ρ * (Real.sqrt T * m) +
          2 * ρ ^ 2 * (Real.sqrt T * m) ^ 2 + 2 * kₕ ^ 2 * (T ^ (1 / 2 - 1 / r) * A) ^ 2) * N := by
        dsimp only [g, coef]
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add (hg₁.add hg₂) hg₃,
          intervalIntegral.integral_add hg₁ hg₂, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero,
          smul_eq_mul]
        calc
          _ ≤ (4 * ρ * m * (Real.sqrt T / (1 / 2)) + T * (2 * ρ ^ 2 * m ^ 2) +
              (kₕ ^ 2 * A ^ 2) * (2 * T ^ (q + 1))) * N := by gcongr; exact ht.2
          _ = _ := by rw [hTimePow, mul_pow, Real.sq_sqrt hT.le]; ring1
      have hBoundU : U ≤ k * ρ * (Real.sqrt T * m) * N * Y := calc
        _ ≤ k * (ρ * m * N) * Real.sqrt T * Y := by dsimp only [U]; gcongr; exact ht.2
        _ = _ := by ring1
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      have hTerm := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left hBoundU (by norm_num : (0 : ℝ) ≤ 4))
      refine (add_le_add hTerm (ENNReal.ofReal_le_ofReal hInt)).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hy := zero_lt_one.trans_le hY
      let z := Real.sqrt T * m
      let a := (T ^ (1 / 2 - 1 / r) * A) ^ 2
      have hz : 0 ≤ z := by dsimp [z]; positivity
      have ha : 0 ≤ a := sq_nonneg _
      change 4 * (k * ρ * z * N * Y) + (8 * ρ * z + 2 * ρ ^ 2 * z ^ 2 + 2 * kₕ ^ 2 * a) * N ≤
        K * Y * (z + z ^ 2 + a) * N
      calc
        _ ≤ (((4 * k * ρ + 8 * ρ) * z + 2 * ρ ^ 2 * z ^ 2 + 2 * kₕ ^ 2 * a) * N) * Y := by
          have hn : 0 ≤ (8 * ρ * z + 2 * ρ ^ 2 * z ^ 2 + 2 * kₕ ^ 2 * a) * N := by positivity
          have h := mul_le_mul_of_nonneg_left hY hn
          linarith only [h]
        _ ≤ (K * (z + z ^ 2 + a) * N) * Y := by
          have hk₁ : 4 * k * ρ + 8 * ρ ≤ K := by
            dsimp only [K]
            linarith [sq_nonneg ρ, sq_nonneg kₕ]
          have hk₂ : 2 * ρ ^ 2 ≤ K := by
            dsimp only [K]
            nlinarith [mul_nonneg hk.le hρ, sq_nonneg kₕ]
          have hk₃ : 2 * kₕ ^ 2 ≤ K := by
            dsimp only [K]
            nlinarith [mul_nonneg hk.le hρ, sq_nonneg ρ]
          have hb : (4 * k * ρ + 8 * ρ) * z + 2 * ρ ^ 2 * z ^ 2 + 2 * kₕ ^ 2 * a ≤
              K * z + K * z ^ 2 + K * a := by gcongr
          rw [← mul_add, ← mul_add] at hb
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hN) hy.le
        _ = _ := by ring1
  have hMeas : AEStronglyMeasurable (fun t => eLpNorm (u t) 4 volume)
      (volume.restrict (Ioc 0 T)) := by
    apply AEMeasurable.aestronglyMeasurable
    apply aemeasurable_restrict_of_measurable_subtype measurableSet_Ioc
    let fourAtLeastOne : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
    let c : C(Ioc 0 T × Torus2, V) :=
      ⟨_, continuous_torusLift_slab (f := u) (hh.1.1.sub hL.1.1).continuousOn⟩
    let toLp := ContinuousMap.toLp (E := V) 4 (volume : Measure Torus2) ℝ
    have he : (fun s : Ioc 0 T => ‖toLp (c.curry s)‖ₑ) =
        fun s : Ioc 0 T => eLpNorm (u s) 4 volume := by
      funext s
      exact (Lp.enorm_def _).trans (eLpNorm_congr_ae
        (ContinuousMap.coeFn_toLp (p := 4) (𝕜 := ℝ) volume (c.curry s)))
    change Measurable (fun s : Ioc 0 T => eLpNorm (u s) 4 volume)
    rw [← he]
    exact (continuous_enorm.comp (toLp.continuous.comp c.curry.continuous)).measurable
  simp only [weightedDerivativeMixedNorm, covariantDerivativeWords, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, weightedWordMixedNorm, covariantDerivativeWord, one_smul]
  change eLpNorm (fun t => eLpNorm (u t) 4 volume) ⊤ (volume.restrict (Ioc 0 T)) ≤ _
  rw [eLpNorm_exponent_top hMeas]
  refine (eLpNormEssSup_le_of_ae_enorm_bound (C := ENNReal.ofReal (K * Y *
    (Real.sqrt T * m + (Real.sqrt T * m) ^ 2 + (T ^ (1 / 2 - 1 / r) * A) ^ 2) * N)) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simpa only [enorm_eq_self] using hFourBound t ht
  · have hYcast : ENNReal.ofReal Y = 1 + X := by
      rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
        ENNReal.ofReal_toReal hX.ne]
    have hz : 0 ≤ Real.sqrt T * m := by positivity
    have ha : 0 ≤ T ^ (1 / 2 - 1 / r) * A := by positivity
    have hkY : 0 ≤ K * Y := by have : 0 ≤ Y := zero_le_one.trans hY; dsimp [K]; positivity
    rw [ENNReal.ofReal_mul (mul_nonneg hkY (by positivity)), hcastN, ENNReal.ofReal_mul hkY,
      ENNReal.ofReal_mul (by dsimp [K]; positivity), hYcast,
      ENNReal.ofReal_add (add_nonneg hz (sq_nonneg _)) (sq_nonneg _),
      ENNReal.ofReal_add hz (sq_nonneg _), ENNReal.ofReal_pow hz, ENNReal.ofReal_pow ha,
      ENNReal.ofReal_mul (Real.sqrt_nonneg T), ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _),
      ENNReal.ofReal_toReal hM.ne, ENNReal.ofReal_toReal hh.2.1.eLpNorm_ne_top]

end LinearApproximation

/-- Internal (S5). `le:remhiggsdet_bound` (L6780–6794),
`lemma:bil-covd-higgsdet-higgsdet-replace-shiggsdet` (L6798–6812) and
`lemma:shiggsdet-linear-approximation` (L6814–6824), for the finite-norm pair. -/
theorem exists_deterministicHiggs_remainder_current_and_linear_bounds_internal
    (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      let κ := kappaOf ϰ
      let r := rOf ϰ
      ∃ c₁ ∈ Ioc (0 : ℝ) 1, ∃ K : ℝ, 0 < K ∧
        ∀ {T : ℝ}, 0 < T → T ≤ 1 →
        ∀ {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V},
          IsDeterministicBackground S κ T B₀ B → IsHiggsDataSplit r H₀ h₀ Hrough₀ →
          let b := deterministicSmallness S C₀ κ r T B h₀ Hrough₀
          b ≤ ENNReal.ofReal c₁ →
          ∃ (C : ℝ → Torus2 → OneFormVal 𝔤) (H L h Lreg : ℝ → Torus2 → V),
            IsDeterministicSystemSol S T B C H H₀ ∧
            deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤ ∧
            deterministicContinuityNorm (higgsAct S) B T κ H < ⊤ ∧
            IsCovHeatPropagation (higgsAct S) κ T B Hrough₀ L ∧
            IsLargeHiggs S r T B C h₀ h ∧ h 0 = h₀ ∧
            IsRegularLinearHiggs S r T B h₀ Lreg ∧
            let F := fun t => curvature S (B t)
            let R := covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀
            let Q := ENNReal.ofReal (T ^ (1 / 2 - 1 / r)) * eLpNorm h₀ (ENNReal.ofReal r) volume +
              ENNReal.ofReal (T ^ ((1 - κ) / 2)) * R
            let w := higgsRemainderNorm S T B (H - L - h)
            let J := fun t => deterministicHiggsCurrent S (B t + C t) (H t)
            let Jh := fun t => deterministicHiggsCurrent S (B t + C t) (h t)
            w ≤ ENNReal.ofReal K * b ^ 2 * ENNReal.ofReal (T ^ (-κ / 2)) * R ∧
            (∀ W : ℝ, 0 ≤ W → w ≤ ENNReal.ofReal W →
              let err := ENNReal.ofReal K * (1 + curvNorm S B F 0 T 1 ^ 2) *
                (ENNReal.ofReal (T ^ (-κ / 2)) * R + ENNReal.ofReal W) * Q
              ∀ (p : ℝ≥0∞) (a : ℝ), (p = 1 ∧ a = 0) ∨ (p = 2 ∧ a = 1 / 2) →
                weightedDerivativeMixedNorm (oneFormAct S.bracket) B T p 2 (fun t => t ^ a) J 0 ≤
                  weightedDerivativeMixedNorm (oneFormAct S.bracket) B T p 2 (fun t => t ^ a) Jh 0 +
                    err) ∧
            weightedDerivativeMixedNorm (higgsAct S) B T ⊤ 4 (fun _ => 1) (h - Lreg) 0 ≤
              ENNReal.ofReal K * gronwallFactor C₀ F 0 T * (1 + curvNorm S B F 0 T 2) ^ 15 *
                Q ^ 2 * eLpNorm h₀ 4 volume := by
  have hNear : ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), ϰ ∈ Ioo 0 (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [exists_deterministicSystemSol_with_estimates S,
    eventually_ge_atTop (0 : ℝ)] with C₀ hExist hC₀
  filter_upwards [hExist, hNear] with ϰ hExist hϰ
  intro κ r
  have hκ : 0 < κ := pow_pos hϰ.1 _
  have hκ' : κ < 1 / 2 :=
    (pow_le_of_le_one hϰ.1.le (by linarith [hϰ.2]) (by decide : (64 : ℕ) ≠ 0)).trans_lt hϰ.2
  have hInv : 1 / r = κ ^ 2 := by
    dsimp only [r, κ]
    rw [one_div, rOf, zpow_neg, inv_inv, kappaOf, ← pow_mul]
    rfl
  have hr₀ : 0 < r := zpow_pos hϰ.1 _
  have hκr : 1 / r < κ / 2 := by rw [hInv]; nlinarith [mul_pos hκ (sub_pos.mpr hκ')]
  have hr : 4 ≤ r := by
    have hi : 1 / r ≤ 1 / 4 := hκr.le.trans (by linarith)
    exact (one_div_le_one_div hr₀ (by norm_num : (0 : ℝ) < 4)).mp hi
  obtain ⟨cSys, hcSys, Ksys, hKsys, hSystem⟩ := hExist
  obtain ⟨cRem, hcRem, Krem, hKrem, hRem⟩ :=
    exists_higgsRemainderNorm_le_of_system_bounds S hκ hκ' hr hκr.le hKsys
  obtain ⟨Kcur, _, hCurrent⟩ :=
    exists_higgsCurrent_replace_large_le S hκ hκ' (by linarith) hκr.le hKsys
  obtain ⟨Kreg, _, hRegBound⟩ := exists_regularLinearHiggsContinuityNorm_le S
  obtain ⟨Klin, hKlin, hLinear⟩ := exists_remainderCurrent_linear_bound S hr
  let c₁ := min cSys (min cRem (1 / (1 + Ksys)))
  let K := max Krem (max Kcur (Klin * (2 * Ksys + 1)))
  have hc : 0 < c₁ := lt_min hcSys.1 (lt_min hcRem.1 (by positivity))
  have hcA : c₁ ≤ cSys := min_le_left _ _
  have hcR : c₁ ≤ cRem := (min_le_right _ _).trans (min_le_left _ _)
  have hcK : c₁ ≤ 1 / (1 + Ksys) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c₁, ⟨hc, hcA.trans hcSys.2⟩, K, hKrem.trans_le (le_max_left _ _), ?_⟩
  intro T hT hT₁ B₀ B H₀ Hrough₀ h₀ hB hSplit b hb
  let F := fun t => curvature S (B t)
  let G := gronwallPertLoss S C₀ T B 10
  let R := covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀
  let A := eLpNorm h₀ (ENNReal.ofReal r) volume
  let Q := ENNReal.ofReal (T ^ (1 / 2 - 1 / r)) * A +
    ENNReal.ofReal (T ^ ((1 - κ) / 2)) * R
  have hbQ : b = G * Q := rfl
  have hG₁ : 1 ≤ G := (one_le_gronwallFactor hC₀ F 0 T).trans
    (gronwallFactor_le_gronwallPertLoss S C₀ T B 10)
  have hQ : Q ≤ b := hbQ ▸ le_mul_of_one_le_left zero_le hG₁
  have hR : R < ⊤ := by
    have hpart : ENNReal.ofReal (T ^ ((1 - κ) / 2)) * R ≤ ENNReal.ofReal c₁ :=
      le_add_self.trans (hQ.trans hb)
    exact ENNReal.lt_top_of_mul_ne_top_right (hpart.trans_lt ENNReal.ofReal_lt_top).ne
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hT _)).ne'
  have hInf := hR
  change (⨅ (L : ℝ → Torus2 → V) (_ : IsCovHeatPropagation (higgsAct S) κ T B Hrough₀ L),
    covHolderNormOf (fun s i => covD (higgsAct S) (B s) i) (-κ) T L) < ⊤ at hInf
  obtain ⟨L, hInf⟩ := iInf_lt_top.mp hInf
  obtain ⟨hL, _⟩ := iInf_lt_top.mp hInf
  obtain ⟨C, H, hSol, _, _, hM, hP, _⟩ :=
    hSystem hT hT₁ hB hSplit (hb.trans (ENNReal.ofReal_le_ofReal hcA))
  obtain ⟨hCurv, hLoss⟩ := deterministicBackground_losses_lt_top S (C₀ := C₀) hκ hκ' hT hT₁ hB
  have hA : A < ⊤ := hSplit.1.eLpNorm_lt_top
  have hMfin : deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤ := by
    refine hM.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hLoss 10)) ?_)
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hA),
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hR)⟩
  have hBase : 1 + curvNorm S B F 0 T 1 < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hCurv 1⟩
  have hPfin : deterministicContinuityNorm (higgsAct S) B T κ H < ⊤ := by
    refine hP.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.pow_lt_top hBase)) ?_)
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA, hR⟩
  have hr₁ : 1 ≤ r := by linarith
  obtain ⟨_, Lreg, hLreg, hReg⟩ :=
    exists_regularLinearHiggs_with_covHeatPropagation S hκ hκ' hr₁ hκr hT hT₁ hB hSplit.1 hSplit.2.1
  have hRegFin : deterministicContinuityNorm (higgsAct S) B T κ Lreg < ⊤ :=
    (hRegBound hκ hκ' hr₁ hκr.le hT hT₁ hB hSplit.1 hSplit.2.1 hLreg).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.pow_lt_top hBase)) ENNReal.ofReal_lt_top) hA)
  obtain ⟨h, hh₀, hh, hhFin⟩ := exists_largeHiggs_of_finite_connectionContinuityNorm S hκ hκ' hr hκr
    hT hT₁ hB hSol.2.1.1 hMfin hLreg hReg hRegFin
  let z := ENNReal.ofReal (Real.sqrt T) * deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C
  have hz : z ≤ ENNReal.ofReal Ksys * G * Q ^ 2 := remainderCurrent_scaled_connection hT hM
  have hScaled : z ≤ 1 := calc
    _ ≤ ENNReal.ofReal Ksys * G * Q ^ 2 := hz
    _ = ENNReal.ofReal Ksys * b * Q := by rw [hbQ]; ring1
    _ ≤ ENNReal.ofReal Ksys * ENNReal.ofReal c₁ * ENNReal.ofReal 1 := by
      gcongr
      exact hQ.trans (hb.trans (ENNReal.ofReal_le_ofReal (hcA.trans hcSys.2)))
    _ ≤ 1 := by
      rw [ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_mul hKsys.le, ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have hcK' := (le_div_iff₀ (show 0 < 1 + Ksys by positivity)).mp hcK
      nlinarith
  refine ⟨C, H, L, h, Lreg, hSol, hMfin, hPfin, hL, hh, hh₀, hReg, ?_, ?_, ?_⟩
  · refine (hRem hC₀ hT hT₁ hB hSol hSplit hh hL hhFin
      (hb.trans (ENNReal.ofReal_le_ofReal hcR)) hM hP).trans ?_
    dsimp only [K]
    gcongr
    exact le_max_left _ _
  · intro W hW hw err p a hp
    refine (hCurrent hT hT₁ hB hSol hh hL W hW hR hScaled hP hw p a hp).trans ?_
    dsimp only [err, K]
    gcongr
    exact (le_max_left _ _).trans (le_max_right _ _)
  · refine (hLinear hT hT₁ hB.1.2.1 hSol.2.1.1 hh hReg (hCurv 1) hMfin).trans ?_
    let X := 1 + curvNorm S B F 0 T 1
    let Y := 1 + curvNorm S B F 0 T 2
    let D := ENNReal.ofReal (T ^ (1 / 2 - 1 / r)) * A
    have hX : X ≤ Y := add_le_add le_rfl (curvNorm_mono_k S B F 0 T (by decide))
    have hY : 1 ≤ Y := le_self_add
    have hz₂ : z ^ 2 ≤ z := by
      simpa only [pow_two, mul_one] using mul_le_mul' (le_refl z) hScaled
    have hD : D ^ 2 ≤ G * Q ^ 2 :=
      (pow_le_pow_left' (show D ≤ Q from le_self_add) 2).trans (le_mul_of_one_le_left zero_le hG₁)
    have hS : z + z ^ 2 + D ^ 2 ≤ ENNReal.ofReal (2 * Ksys + 1) * (G * Q ^ 2) := calc
      _ ≤ ENNReal.ofReal Ksys * G * Q ^ 2 + ENNReal.ofReal Ksys * G * Q ^ 2 + G * Q ^ 2 :=
        add_le_add (add_le_add hz (hz₂.trans hz)) hD
      _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) zero_le_one,
          ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)), ENNReal.ofReal_ofNat, ENNReal.ofReal_one]
        ring1
    change ENNReal.ofReal Klin * X * (z + z ^ 2 + D ^ 2) * eLpNorm h₀ 4 volume ≤ _
    calc
      _ ≤ ENNReal.ofReal Klin * Y * (ENNReal.ofReal (2 * Ksys + 1) * (G * Q ^ 2)) *
          eLpNorm h₀ 4 volume := by gcongr
      _ = ENNReal.ofReal (Klin * (2 * Ksys + 1)) * gronwallFactor C₀ F 0 T * Y ^ 11 *
          Q ^ 2 * eLpNorm h₀ 4 volume := by
        rw [ENNReal.ofReal_mul hKlin.le]
        change _ * _ * (_ * ((gronwallFactor C₀ F 0 T * Y ^ 10) * Q ^ 2)) * _ = _
        ring1
      _ ≤ _ := by
        change _ ≤ ENNReal.ofReal K * gronwallFactor C₀ F 0 T * Y ^ 15 * Q ^ 2 * eLpNorm h₀ 4 volume
        have hpow : Y ^ 11 ≤ Y ^ 15 := pow_le_pow_right₀ hY (by decide)
        gcongr
        exact (le_max_right _ _).trans (le_max_right _ _)

end YangMillsGlobal.Proofs

end
