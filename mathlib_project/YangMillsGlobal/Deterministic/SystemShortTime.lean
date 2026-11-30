/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Deterministic.System
public import YangMillsGlobal.Heat.PositiveTimeEvolution
public import YangMillsGlobal.YMFlow.RoughBackgroundMild
public import YangMillsGlobal.YMFlow.RoughBackgroundNormalizedForce

import YangMillsGlobal.Heat.PositiveTimeKernel
import YangMillsGlobal.Gauge.FourierDensity
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.RoughCoefficientBounds
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Deterministic.SystemNormTransfer
import YangMillsGlobal.Deterministic.SystemShortTimeRegularity
import YangMillsGlobal.SYMHEps.CoefficientGrowth
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.Gauge.ChartSmoothBootstrap
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Module
import Mathlib.Topology.MetricSpace.Contracting

/-! # Weighted short-time fixed points for the deterministic system

The two zero-data flat corrections in §5 of `Yang-Mills_Global.tex` (L6706–6720,
L6921) have separate value and first-derivative weights. This module bounds their
normalized forcing and constructs a classical fixed point on a short positive slab.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal TensorProduct Topology

namespace YangMillsGlobal.Proofs

section Contraction

variable {X Y P Q : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]

private theorem exists_shortTimePairFixedPoint {T M L q : ℝ}
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hq : 0 ≤ q) (hball : q * M ≤ 1) (hsmall : q * L < 1)
    (A : C(Icc 0 T, X) →L[ℝ] C(Icc 0 T, P)) (B : C(Icc 0 T, Y) →L[ℝ] C(Icc 0 T, Q))
    (hA : ‖A‖ ≤ q) (hB : ‖B‖ ≤ q)
    (N : C(Icc 0 T × (P × Q), X × Y))
    (hN : ∀ t z, ‖z‖ ≤ 1 → ‖N (t, z)‖ ≤ M)
    (hLip : ∀ t z w, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 →
      ‖N (t, z) - N (t, w)‖ ≤ L * ‖z - w‖) :
    ∃ u : C(Icc 0 T, P), ∃ v : C(Icc 0 T, Q),
      ‖(u, v)‖ ≤ 1 ∧
      let f := N.comp ((ContinuousMap.id _).prodMk (u.prodMk v))
      u = A ((ContinuousMap.fst : C(X × Y, X)).comp f) ∧
        v = B ((ContinuousMap.snd : C(X × Y, Y)).comp f) := by
  let Z := C(Icc 0 T, P) × C(Icc 0 T, Q)
  let F (z : Z) := N.comp ((ContinuousMap.id _).prodMk (z.1.prodMk z.2))
  let fst (z : Z) := (ContinuousMap.fst : C(X × Y, X)).comp (F z)
  let snd (z : Z) := (ContinuousMap.snd : C(X × Y, Y)).comp (F z)
  let Φ (z : Z) : Z := (A (fst z), B (snd z))
  let D := Metric.closedBall (0 : Z) 1
  have hD (z : Z) : z ∈ D ↔ ‖z‖ ≤ 1 := by
    simp only [D, Metric.mem_closedBall, dist_zero_right]
  have hEval (z : Z) (t : Icc 0 T) : ‖(z.1 t, z.2 t)‖ ≤ ‖z‖ :=
    max_le_max (z.1.norm_coe_le_norm t) (z.2.norm_coe_le_norm t)
  have hAop (f : C(Icc 0 T, X)) : ‖A f‖ ≤ q * ‖f‖ :=
    (A.le_opNorm f).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  have hBop (f : C(Icc 0 T, Y)) : ‖B f‖ ≤ q * ‖f‖ :=
    (B.le_opNorm f).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  have hForce (z : Z) (hz : ‖z‖ ≤ 1) (t : Icc 0 T) : ‖F z t‖ ≤ M :=
    hN t _ ((hEval z t).trans hz)
  have hMaps : MapsTo Φ D D := by
    intro z hz
    apply (hD _).2
    change max ‖A (fst z)‖ ‖B (snd z)‖ ≤ _
    refine (max_le ?_ ?_).trans hball
    · apply (hAop _).trans
      refine mul_le_mul_of_nonneg_left ((ContinuousMap.norm_le _ hM).2 fun t => ?_) hq
      exact (le_max_left _ _).trans (hForce z ((hD z).1 hz) t)
    · apply (hBop _).trans
      refine mul_le_mul_of_nonneg_left ((ContinuousMap.norm_le _ hM).2 fun t => ?_) hq
      exact (le_max_right _ _).trans (hForce z ((hD z).1 hz) t)
  have hDiff (z w : Z) (hz : z ∈ D) (hw : w ∈ D) (t : Icc 0 T) :
      ‖F z t - F w t‖ ≤ L * ‖z - w‖ :=
    (hLip t _ _ ((hEval z t).trans ((hD z).1 hz))
      ((hEval w t).trans ((hD w).1 hw))).trans
      (mul_le_mul_of_nonneg_left (hEval (z - w) t) hL)
  let k : ℝ≥0 := ⟨q * L, mul_nonneg hq hL⟩
  have hContr : ContractingWith k (hMaps.restrict Φ D D) := by
    refine ⟨hsmall, LipschitzWith.of_dist_le_mul fun z w => ?_⟩
    change dist (Φ z.1) (Φ w.1) ≤ (q * L) * dist z.1 w.1
    rw [dist_eq_norm, dist_eq_norm, mul_assoc]
    change max ‖A (fst z.1) - A (fst w.1)‖ ‖B (snd z.1) - B (snd w.1)‖ ≤ _
    have hnonneg : 0 ≤ L * ‖z.1 - w.1‖ := mul_nonneg hL (norm_nonneg _)
    apply max_le
    · rw [← map_sub]
      refine (hAop _).trans (mul_le_mul_of_nonneg_left
        ((ContinuousMap.norm_le _ hnonneg).2 fun t => ?_) hq)
      exact (le_max_left _ _).trans (hDiff z.1 w.1 z.2 w.2 t)
    · rw [← map_sub]
      refine (hBop _).trans (mul_le_mul_of_nonneg_left
        ((ContinuousMap.norm_le _ hnonneg).2 fun t => ?_) hq)
      exact (le_max_right _ _).trans (hDiff z.1 w.1 z.2 w.2 t)
  obtain ⟨z, hz, heq, _⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hMaps hContr
    ((hD 0).2 (by simp)) (edist_ne_top _ _)
  exact ⟨z.1, z.2, (hD z).1 hz, (congrArg Prod.fst heq).symm, (congrArg Prod.snd heq).symm⟩

end Contraction

noncomputable local instance shortTimeDirectionGroup (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup ((Fin 2 → ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance shortTimeDirectionSpace (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : NormedSpace ℝ ((Fin 2 → ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

noncomputable local instance shortTimeDerivativeGroup (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup C(Torus2, (Fin 2 → ℝ) →L[ℝ] E) := inferInstance

noncomputable local instance shortTimeDerivativeSpace (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ C(Torus2, (Fin 2 → ℝ) →L[ℝ] E) := inferInstance

local instance shortTimeDerivativeNormSMul (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormSMulClass ℝ C(Torus2, (Fin 2 → ℝ) →L[ℝ] E) :=
  @NormedSpace.toNormSMulClass ℝ _ _ _ (shortTimeDerivativeSpace E)

noncomputable local instance shortTimeJetFieldsSpace (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : NormedSpace ℝ (TorusJetFields E) := inferInstance

noncomputable local instance shortTimeOutputSpace (E : Type*) (T : ℝ)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ C(Icc (0 : ℝ) T, TorusJetFields E) := inferInstance

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Internal (L6921). Two zero-data corrections with separate weights have a short mild
fixed point when the normalized forcing is bounded and Lipschitz on the unit ball.
The value and derivative bounds refer to the same compatible spatial jets. -/
theorem exists_shortTime_weightedFlatJet_pair {T b γ : ℝ}
    (hT : 0 < T) (hT₁ : T ≤ 1) (hb : b < 1) (hγ : 0 ≤ γ)
    (N : C(Icc 0 T × (TorusJetFields E × TorusJetFields F), C(Torus2, E) × C(Torus2, F)))
    {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hN : ∀ t z, ‖z‖ ≤ 1 → ‖N (t, z)‖ ≤ M)
    (hLip : ∀ t z w, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 →
      ‖N (t, z) - N (t, w)‖ ≤ L * ‖z - w‖) :
    ∃ U : Ioc 0 T, ∃ f : C(Icc 0 (U : ℝ), C(Torus2, E)),
      ∃ g : C(Icc 0 (U : ℝ), C(Torus2, F)), ∀ t : Icc 0 (U : ℝ),
        let z := (roughJetWeight 0 t (roughFlatJetDuhamel U.2.1.le b f t),
          roughJetWeight γ t (roughFlatJetDuhamel U.2.1.le b g t))
        ‖z‖ ≤ 1 ∧
          (f t, g t) = N (⟨t, t.2.1, t.2.2.trans U.2.2⟩, z) := by
  obtain ⟨C₀, hC₀, hA⟩ := exists_roughFlatJetDuhamelCLM (E := E) 0 b le_rfl hb
  obtain ⟨C₁, hC₁, hB⟩ := exists_roughFlatJetDuhamelCLM (E := F) γ b hγ hb
  let C := max C₀ C₁
  have hC : 0 ≤ C := hC₀.trans (le_max_left _ _)
  let K := max 1 (max M L)
  have hMK : M ≤ K := (le_max_left ..).trans (le_max_right ..)
  have hLK : L ≤ K := (le_max_right ..).trans (le_max_right ..)
  have hLim : Tendsto (fun s : ℝ => C * s ^ (1 - b) * K) (𝓝[>] 0) (𝓝 0) := by
    have hcont := ((Real.continuous_rpow_const (sub_nonneg.mpr hb.le)).const_mul C).mul_const K
    simpa only [Real.zero_rpow (sub_ne_zero.mpr hb.ne.symm), mul_zero, zero_mul] using
      (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hMem : ∀ᶠ s in 𝓝[>] 0, s ∈ Ioc 0 T := Ioc_mem_nhdsGT hT
  obtain ⟨s, hs, hsmall⟩ := (hMem.and
    (hLim.eventually_lt_const (by norm_num : (0 : ℝ) < 1))).exists
  let U : Ioc 0 T := ⟨s, hs⟩
  let q := C * s ^ (1 - b)
  have hq : 0 ≤ q := mul_nonneg hC (Real.rpow_nonneg hs.1.le _)
  have hs₁ := hs.2.trans hT₁
  obtain ⟨A, hAn, hAe⟩ := hA hs.1.le hs₁
  obtain ⟨B, hBn, hBe⟩ := hB hs.1.le hs₁
  have hAq : ‖A‖ ≤ q := hAn.trans (by
    rw [add_zero]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hs.1.le _))
  have hBq : ‖B‖ ≤ q := hBn.trans (by
    refine (mul_le_mul_of_nonneg_right (le_max_right C₀ C₁)
      (Real.rpow_nonneg hs.1.le _)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hs.1 hs₁ (by linarith)) hC)
  let i : C(Icc 0 s, Icc 0 T) :=
    ⟨fun t => ⟨t, t.2.1, t.2.2.trans hs.2⟩, continuous_subtype_val.subtype_mk _⟩
  let N' := N.comp ((i.comp ContinuousMap.fst).prodMk ContinuousMap.snd)
  obtain ⟨u, v, huv, hu, hv⟩ := exists_shortTimePairFixedPoint hM hL hq
    ((mul_le_mul_of_nonneg_left hMK hq).trans hsmall.le)
    ((mul_le_mul_of_nonneg_left hLK hq).trans_lt hsmall) A B hAq hBq N'
    (fun t => hN (i t)) (fun t => hLip (i t))
  let p := N'.comp ((ContinuousMap.id _).prodMk (u.prodMk v))
  let f := ContinuousMap.fst.comp p
  let g := ContinuousMap.snd.comp p
  have hEq (t : Icc 0 s) :
      (u t, v t) = (roughJetWeight 0 t (roughFlatJetDuhamel hs.1.le b f t),
        roughJetWeight γ t (roughFlatJetDuhamel hs.1.le b g t)) := by
    exact Prod.ext ((ContinuousMap.congr_fun hu t).trans (hAe f t))
      ((ContinuousMap.congr_fun hv t).trans (hBe g t))
  refine ⟨U, f, g, fun t => ?_⟩
  dsimp only
  rw [← hEq t]
  exact ⟨(max_le_max (u.norm_coe_le_norm t) (v.norm_coe_le_norm t)).trans huv, rfl⟩

section Force

variable {P E₁ E₂ : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- Internal (L6921). A pointwise force restricted to a closed unit ball extends
continuously through the rough initial face after increasing its time exponent.
The input is projected radially onto the ball outside the fixed point's range. -/
theorem exists_shortTime_weightedForce {T β b M L : ℝ} (hβ : β < b)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (A : (ℝ × P) → E₁ × E₂)
    (hA : ContinuousOn A (Ioc 0 T ×ˢ univ))
    (hBound : ∀ t ∈ Ioc 0 T, ∀ z, ‖z‖ ≤ 1 → ‖A (t, z)‖ ≤ M * t ^ (-β))
    (hDiff : ∀ t ∈ Ioc 0 T, ∀ z w, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 →
      ‖A (t, z) - A (t, w)‖ ≤ (L * t ^ (-β)) * ‖z - w‖) :
    ∃ N : C(Icc 0 T × P, E₁ × E₂),
      (∀ (t : Icc 0 T) z, (t : ℝ) = 0 → N (t, z) = 0) ∧
      (∀ (t : Icc 0 T) z, 0 < (t : ℝ) → ‖z‖ ≤ 1 →
        N (t, z) = (t : ℝ) ^ b • A (t, z)) ∧
      (∀ t z, ‖N (t, z)‖ ≤ M * (t : ℝ) ^ (b - β)) ∧
      (∀ t z w, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 →
        ‖N (t, z) - N (t, w)‖ ≤ (L * (t : ℝ) ^ (b - β)) * ‖z - w‖) := by
  let r (z : P) := (max 1 ‖z‖)⁻¹ • z
  have hr : Continuous r :=
    ((continuous_const.max continuous_norm).inv₀ (fun z =>
      (zero_lt_one.trans_le (le_max_left 1 ‖z‖)).ne')).smul continuous_id
  have hrBall (z : P) : ‖r z‖ ≤ 1 := by
    have h : 0 < max 1 ‖z‖ := zero_lt_one.trans_le (le_max_left _ _)
    change ‖(max 1 ‖z‖)⁻¹ • z‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h.le), inv_mul_eq_div]
    exact (div_le_one h).2 (le_max_right _ _)
  have hrId (z : P) (hz : ‖z‖ ≤ 1) : r z = z := by
    simp only [r, max_eq_left hz, inv_one, one_smul]
  let N (p : Icc 0 T × P) :=
    if 0 < (p.1 : ℝ) then (p.1 : ℝ) ^ b • A (p.1, r p.2) else 0
  have hScaled (t : ℝ) (ht : 0 < t) : t ^ b * t ^ (-β) = t ^ (b - β) := by
    rw [← Real.rpow_add ht, sub_eq_add_neg]
  have hN (p : Icc 0 T × P) : ‖N p‖ ≤ M * (p.1 : ℝ) ^ (b - β) := by
    dsimp only [N]
    by_cases ht : 0 < (p.1 : ℝ)
    · rw [ite_eq_left ht, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
      calc
        _ ≤ (p.1 : ℝ) ^ b * (M * (p.1 : ℝ) ^ (-β)) :=
          mul_le_mul_of_nonneg_left (hBound p.1 ⟨ht, p.1.2.2⟩ _ (hrBall p.2))
            (Real.rpow_nonneg ht.le _)
        _ = _ := by rw [mul_left_comm, hScaled _ ht]
    · rw [ite_eq_right ht, norm_zero]
      exact mul_nonneg hM (Real.rpow_nonneg p.1.2.1 _)
  have htCont : Continuous (fun p : Icc 0 T × P => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hNcont : Continuous N := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : 0 < (p.1 : ℝ)
    · let s : Set (Icc 0 T × P) := {q | 0 < (q.1 : ℝ)}
      have hs : ∀ᶠ q in 𝓝 p, q ∈ s := (isOpen_lt continuous_const htCont).mem_nhds hp
      have hOn : ContinuousOn (fun q : Icc 0 T × P =>
          (q.1 : ℝ) ^ b • A (q.1, r q.2)) s := by
        apply (htCont.continuousOn.rpow_const (fun q hq => Or.inl (ne_of_gt hq))).smul
        exact hA.comp (htCont.prodMk (hr.comp continuous_snd)).continuousOn
          (fun q hq => ⟨⟨hq, q.1.2.2⟩, mem_univ _⟩)
      have hc : ContinuousAt (fun q : Icc 0 T × P =>
          (q.1 : ℝ) ^ b • A (q.1, r q.2)) p := (hOn p hp).continuousAt hs
      exact hc.congr (hs.mono fun q hq => (ite_eq_left hq).symm)
    · have hp₀ : (p.1 : ℝ) = 0 := le_antisymm (le_of_not_gt hp) p.1.2.1
      change Tendsto N (𝓝 p) (𝓝 (N p))
      rw [show N p = 0 from ite_eq_right hp]
      apply squeeze_zero_norm' (Eventually.of_forall hN)
      have hcont := (((Real.continuous_rpow_const (sub_nonneg.mpr hβ.le)).comp
        htCont).const_mul M).continuousAt (x := p)
      simpa only [Function.comp_apply, hp₀, Real.zero_rpow (sub_ne_zero.mpr hβ.ne.symm),
        mul_zero] using hcont.tendsto
  refine ⟨⟨N, hNcont⟩, ?_, ?_, fun t z => hN (t, z), ?_⟩
  · intro t z ht
    change N (t, z) = 0
    simp only [N, ht, lt_self_iff_false, ite_false]
  · intro t z ht hz
    change N (t, z) = _
    simp only [N, ite_eq_left ht, hrId z hz]
  · intro t z w hz hw
    change ‖N (t, z) - N (t, w)‖ ≤ _
    by_cases ht : 0 < (t : ℝ)
    · simp only [N, ite_eq_left ht, hrId z hz, hrId w hw, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
      calc
        _ ≤ (t : ℝ) ^ b * ((L * (t : ℝ) ^ (-β)) * ‖z - w‖) :=
          mul_le_mul_of_nonneg_left (hDiff t ⟨ht, t.2.2⟩ z w hz hw)
            (Real.rpow_nonneg ht.le _)
        _ = _ := by rw [← mul_assoc, mul_left_comm ((t : ℝ) ^ b), hScaled _ ht]
    · simp only [N, ite_eq_right ht, sub_zero, norm_zero]
      exact mul_nonneg (mul_nonneg hL (Real.rpow_nonneg t.2.1 _)) (norm_nonneg _)

end Force

/-- Internal (L6709–6711, L6921). A zero-datum weighted flat Duhamel jet has
both uniform and weak zero initial traces. These conclusions use the
unweighted value path, even when the Picard norm weights the value. -/
theorem roughFlatJetDuhamel_shortTime_zeroTraces {T b : ℝ}
    (hT : 0 ≤ T) (hT₁ : T ≤ 1) (hb : b < 1) (f : C(Icc 0 T, C(Torus2, E))) :
    let v (t : ℝ) : Torus2 → E := (roughFlatJetDuhamel hT b f t).1.1
    v 0 = 0 ∧ HasUniformZeroInitialTrace T v ∧ HasWeakInitialTrace T v (0 : TestDual E) := by
  intro v
  obtain ⟨R, hR₀, hR⟩ := exists_roughFlatDuhamel_valuePath hT hT₁ hb f
  let S := IccExtend hT R
  have hS : Continuous S := R.continuous.Icc_extend'
  have hS₀ : S 0 = 0 := (IccExtend_left hT R).trans hR₀
  have hVal (t : ℝ) (ht : t ∈ Icc 0 T) : (S t : Torus2 → E) = v t :=
    congrArg DFunLike.coe ((IccExtend_of_mem hT R ht).trans (hR ⟨t, ht⟩))
  have hLim : Tendsto (fun t => ‖S t‖) (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
    simpa only [hS₀, norm_zero] using (hS.norm.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨?_, ?_, ?_⟩
  · rw [← hVal 0 ⟨le_rfl, hT⟩, hS₀]
    rfl
  · have hLim' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hLim
    rw [ENNReal.ofReal_zero] at hLim'
    refine tendsto_order.2 ⟨fun a ha => (not_lt_zero ha).elim, fun a ha => ?_⟩
    filter_upwards [self_mem_nhdsWithin, (tendsto_order.1 hLim').2 a ha] with t ht hta
    refine lt_of_le_of_lt (iSup_le fun x => ?_) hta
    rw [← hVal t (Ioc_subset_Icc_self ht), ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((S t).norm_coe_le_norm x)
  · intro φ
    let ψ : C(Torus2, ℝ) := ⟨φ, continuous_testFunction φ⟩
    let M := ‖ψ‖ * (volume (univ : Set Torus2)).toReal
    change Tendsto (fun t => ∫ x, (φ : Torus2 → ℝ) x • v t x) _ (𝓝 0)
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hLim.const_mul M)
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [← hVal t (Ioc_subset_Icc_self ht), mul_right_comm ‖ψ‖]
    refine norm_integral_le_of_norm_le_const (ae_of_all _ fun x => ?_)
    rw [norm_smul]
    exact mul_le_mul (ψ.norm_coe_le_norm x) ((S t).norm_coe_le_norm x)
      (norm_nonneg _) (norm_nonneg _)

section System

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (L6706–6720, L6921). The flat force for the connection correction. -/
@[expose] noncomputable def shortTimeConnectionFlatForce (S : YMHSetting n 𝔤 V)
    (B C : Torus2 → OneFormVal 𝔤) (H : Torus2 → V) (x : Torus2) : OneFormVal 𝔤 :=
  backgroundFlatForcing S B C x + deterministicHiggsCurrent S (B + C) H x

/-- Internal (L6706–6720, L6921). The flat force for the Higgs correction
after subtracting the two linear propagations. -/
@[expose] noncomputable def shortTimeHiggsFlatForce (S : YMHSetting n 𝔤 V)
    (B C : Torus2 → OneFormVal 𝔤) (R H : Torus2 → V) (x : Torus2) : V :=
  (∑ j, covLapFirstOrder S.ρStar.toContinuousLinearMap B j x (torusPartial j R x)) +
    covLapZerothOrder S.ρStar.toContinuousLinearMap B x (R x) +
      deterministicHiggsForce S B C H x

private theorem weakTrace_of_shortTime_propagation (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2) (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {v₀ : TestDual V} {v : ℝ → Torus2 → V}
    (hv : IsCovHeatPropagation (higgsAct S) κ T B v₀ v) : HasWeakInitialTrace T v v₀ := by
  obtain ⟨w, hw, hw₀, hrep⟩ := hv.2.1
  intro φ
  have hN := (hw.2 0 ⟨le_rfl, hT.le⟩).mono_left (nhdsWithin_mono _ Ioc_subset_Icc_self)
  have hFin : ∀ᶠ s in 𝓝[Ioc 0 T] (0 : ℝ), negHolderNorm (-κ) (w s - w 0) ≠ ⊤ :=
    (hN.eventually (Iio_mem_nhds (show (0 : ℝ≥0∞) < ⊤ by simp))).mono fun _ hs => hs.ne
  have hReal : Tendsto (fun s => (negHolderNorm (-κ) (w s - w 0)).toReal)
      (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hN
  have hEval : Tendsto (fun s => (w s - w 0) φ) (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun s =>
      negNormOrderConst * (negHolderNorm (-κ) (w s - w 0)).toReal * cNorm 6 φ)
    · exact hFin.mono fun s hs => norm_apply_le_negHolderNorm_mul_cNorm hκ hκ₂ hs φ
    · simpa only [mul_zero, zero_mul] using (hReal.const_mul negNormOrderConst).mul_const
        (cNorm 6 (φ : Torus2 → ℝ))
  have hLimit := hEval.add (tendsto_const_nhds (x := w 0 φ))
  rw [zero_add] at hLimit
  rw [← hw₀]
  refine hLimit.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [LinearMap.sub_apply, sub_add_cancel, hrep s hs φ]

/-- Internal (L6706–6720, L6921). The two flat correction equations assemble into the
deterministic system with the sum of the two linear initial data. -/
theorem isDeterministicSystemSol_shortTime_of_flat (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2) (hT : 0 < T)
    {B C : ℝ → Torus2 → OneFormVal 𝔤} {L Lreg R : ℝ → Torus2 → V}
    {H₀ Hrough₀ : TestDual V}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hL : IsCovHeatPropagation (higgsAct S) κ T B Hrough₀ L)
    (hLreg : IsCovHeatPropagation (higgsAct S) κ T B (H₀ - Hrough₀) Lreg)
    (hC : IsClassicalSolOn (fun t v x =>
      flatLap v x + shortTimeConnectionFlatForce S (B t) (C t) ((L + Lreg + R) t) x)
      (Ioc 0 T) C)
    (hR : IsClassicalSolOn (fun t v x =>
      flatLap v x + shortTimeHiggsFlatForce S (B t) (C t) (R t) ((L + Lreg + R) t) x)
      (Ioc 0 T) R)
    (hC₀ : HasUniformZeroInitialTrace T C) (hR₀ : HasWeakInitialTrace T R (0 : TestDual V)) :
    IsDeterministicSystemSol S T B C (L + Lreg + R) H₀ := by
  let H := L + Lreg + R
  have hH : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) => H q.1 (torusProj q.2))
      (Ioc 0 T ×ˢ univ) := (hL.1.1.add hLreg.1.1).add hR.1
  apply (isDeterministicSystemSol_iff_isExpanded S hB).2
  refine ⟨hT, ⟨hC.1, ?_⟩, ⟨hH, ?_⟩, hC₀, ?_⟩
  · intro t ht x
    have ht' := interior_subset ht
    apply (hC.2 t ht x).congr_deriv
    dsimp only
    unfold shortTimeConnectionFlatForce deterministicConnectionForce
    rw [← add_assoc, flatLap_add_backgroundFlatForcing_eq S
      (contDiff_torusLift_slice (hB.1.of_le (by simp)) ht')
      (contDiff_torusLift_slice (hC.1.of_le (by simp)) ht'), add_assoc]
  · intro t ht x
    have ht' := interior_subset ht
    have h₁ : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) := by simp
    have h₂ : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞) := by simp
    have hBs := contDiff_torusLift_slice (hB.1.of_le h₁) ht'
    have hLs := contDiff_torusLift_slice (hL.1.1.of_le h₂) ht'
    have hLregs := contDiff_torusLift_slice (hLreg.1.1.of_le h₂) ht'
    have hRs := contDiff_torusLift_slice (hR.1.of_le h₂) ht'
    let Δ := covLap (higgsAct S) (B t)
    have hAdd {u v : Torus2 → V} (hu : ContDiff ℝ 2 (u ∘ torusProj))
        (hv : ContDiff ℝ 2 (v ∘ torusProj)) : Δ (u + v) = Δ u + Δ v := by
      have h := covLap_sub_of_contDiff (higgsAct S) (u := u + v) hBs (hu.add hv) hv
      change Δ (u + v - v) = Δ (u + v) - Δ v at h
      rw [add_sub_cancel_right] at h
      exact (eq_sub_iff_add_eq.mp h).symm
    have hFlat := covLap_eq_sum_torusPartial_add S.ρStar.toContinuousLinearMap hBs hRs x
    change Δ (R t) x = _ at hFlat
    have hRΔ :
        flatLap (R t) x + shortTimeHiggsFlatForce S (B t) (C t) (R t) (H t) x =
          Δ (R t) x + deterministicHiggsForce S (B t) (C t) (H t) x := by
      rw [hFlat, Finset.sum_add_distrib]
      dsimp only [flatLap, shortTimeHiggsFlatForce]
      abel
    have hD := ((hL.1.2 t ht x).add (hLreg.1.2 t ht x)).add (hR.2 t ht x)
    apply hD.congr_deriv
    change Δ (L t) x + Δ (Lreg t) x +
      (flatLap (R t) x + shortTimeHiggsFlatForce S (B t) (C t) (R t) (H t) x) = _
    rw [hRΔ]
    change _ = Δ (L t + Lreg t + R t) x + _
    rw [hAdd (u := L t + Lreg t) (hLs.add hLregs) hRs, hAdd hLs hLregs]
    simp only [Pi.add_apply]
    abel
  · intro φ
    have hW := ((weakTrace_of_shortTime_propagation S hκ hκ₂ hT hL φ).add
      (weakTrace_of_shortTime_propagation S hκ hκ₂ hT hLreg φ)).add (hR₀ φ)
    simp only [LinearMap.sub_apply, LinearMap.zero_apply, add_zero] at hW
    rw [show Hrough₀ φ + (H₀ φ - Hrough₀ φ) = H₀ φ by abel] at hW
    refine hW.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hInt {v : ℝ → Torus2 → V}
        (hv : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) => v q.1 (torusProj q.2))
          (Ioc 0 T ×ˢ univ)) : Integrable (fun x => (φ : Torus2 → ℝ) x • v t x) := by
      have hc : Continuous (v t) :=
        continuous_of_continuous_comp_torusProj (contDiff_torusLift_slice hv ht).continuous
      exact ((continuous_testFunction φ).smul hc).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    simp only [Pi.add_apply, smul_add]
    exact ((integral_add ((hInt hL.1.1).add (hInt hLreg.1.1)) (hInt hR.1)).trans
      (congrArg (· + _) (integral_add (hInt hL.1.1) (hInt hLreg.1.1)))).symm

private theorem exists_shortTime_covDivBound (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsDeterministicBackground S κ T B₀ B) :
    ∃ M : ℝ, ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      t ^ ((2 + κ) / 2) * ‖covDivCurvature S (B t) x‖ ≤ M := by
  let Q (j : Fin 2) := ⨆ t ∈ Ioc 0 T, ⨆ x : Torus2,
    ENNReal.ofReal (t ^ (1 + κ / 2)) *
      ‖covD S.bracket (B t) j (fun y => curvature S (B t) y 0 1) x‖ₑ
  have hQ (j : Fin 2) : Q j ≠ ⊤ :=
    ((Finset.single_le_sum (f := Q) (fun _ _ => zero_le) (Finset.mem_univ j)).trans_lt
      hB.2.2).ne
  refine ⟨(Q 1).toReal + (Q 0).toReal, fun t ht x => ?_⟩
  have hD (j : Fin 2) : t ^ (1 + κ / 2) *
      ‖covD S.bracket (B t) j (fun y => curvature S (B t) y 0 1) x‖ ≤ (Q j).toReal := by
    refine (ENNReal.ofReal_le_iff_le_toReal (hQ j)).mp ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), ofReal_norm]
    exact le_iSup_of_le t (le_iSup_of_le ht (le_iSup (fun y =>
      ENNReal.ofReal (t ^ (1 + κ / 2)) *
        ‖covD S.bracket (B t) j (fun z => curvature S (B t) z 0 1) y‖ₑ) x))
  rw [show (2 + κ) / 2 = 1 + κ / 2 by ring]
  refine (mul_le_mul_of_nonneg_left (norm_oneFormVal_le _) (Real.rpow_nonneg ht.1.le _)).trans ?_
  rw [mul_add, covDivCurvature_apply_zero, covDivCurvature_apply_one, norm_neg]
  exact add_le_add (hD 1) (hD 0)

private theorem exists_shortTime_curvatureBound (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsDeterministicBackground S κ T B₀ B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc 0 T, ∀ x : Torus2, ∀ i j,
      t ^ ((1 + κ) / 2) * ‖curvature S (B t) x i j‖ ≤ M := by
  let Q := ⨆ t ∈ Ioc 0 T, ⨆ x : Torus2,
    ENNReal.ofReal (t ^ ((1 + κ) / 2)) * ‖curvature S (B t) x 0 1‖ₑ
  refine ⟨Q.toReal, ENNReal.toReal_nonneg, fun t ht x i j => ?_⟩
  have h₀ :
      t ^ ((1 + κ) / 2) * ‖curvature S (B t) x 0 1‖ ≤ Q.toReal := by
    apply (ENNReal.ofReal_le_iff_le_toReal hB.2.1.ne).mp
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), ofReal_norm]
    exact le_iSup_of_le t (le_iSup_of_le ht (le_iSup (fun y =>
      ENNReal.ofReal (t ^ ((1 + κ) / 2)) * ‖curvature S (B t) y 0 1‖ₑ) x))
  fin_cases i <;> fin_cases j
  · simp [curvature_self]
  · exact h₀
  · change t ^ ((1 + κ) / 2) * ‖curvature S (B t) x 1 0‖ ≤ Q.toReal
    simpa only [curvature_swap S (B t) x 1 0, norm_neg] using h₀
  · simp [curvature_self]

private theorem shortTime_linearCovBounds (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤} {v : ℝ → Torus2 → V}
    (hB : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hv : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => v z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hfin : deterministicContinuityNorm (higgsAct S) B T κ v < ⊤) :
    ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      t ^ (κ / 2) * ‖v t x‖ ≤ (deterministicContinuityNorm (higgsAct S) B T κ v).toReal ∧
      ∀ j, t ^ ((1 + κ) / 2) * ‖covD (higgsAct S) (B t) j (v t) x‖ ≤
        (deterministicContinuityNorm (higgsAct S) B T κ v).toReal := by
  intro t ht x
  have hm := (deterministicContinuityNorm_compare_pointwise_jets
    (higgsAct S) (a := κ) hT hB hv).1
  have hb (j : Fin 3) :
      t ^ ((((j : ℕ) : ℝ) + κ) / 2) *
        deterministicForceJetSize (higgsAct S) (B t) (v t) x j ≤
          (deterministicContinuityNorm (higgsAct S) B T κ v).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp (by
      apply le_trans _ hm
      refine le_iSup_of_le j (le_iSup_of_le t (le_iSup_of_le ht ?_))
      exact le_iSup (fun y : Torus2 => ENNReal.ofReal (t ^ ((((j : ℕ) : ℝ) + κ) / 2) *
        deterministicForceJetSize (higgsAct S) (B t) (v t) y j)) x)
  refine ⟨?_, fun j => ?_⟩
  · simpa [deterministicForceJetSize, covariantDerivativeWords, covariantDerivativeWord] using hb 0
  · have hword : ‖covD (higgsAct S) (B t) j (v t) x‖ ≤
        deterministicForceJetSize (higgsAct S) (B t) (v t) x 1 := by
      have hsum : deterministicForceJetSize (higgsAct S) (B t) (v t) x 1 =
          ‖covD (higgsAct S) (B t) 0 (v t) x‖ + ‖covD (higgsAct S) (B t) 1 (v t) x‖ := by
        simp [deterministicForceJetSize, covariantDerivativeWords, covariantDerivativeWord]
      rw [hsum]
      fin_cases j
      · exact le_add_of_nonneg_right (norm_nonneg _)
      · exact le_add_of_nonneg_left (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_left hword (Real.rpow_nonneg ht.1.le _)).trans (by
      simpa using hb 1)

private abbrev ShortTimePoint (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E × ((Fin 2 → ℝ) →L[ℝ] E)

private abbrev ShortTimeData (𝔤 V : Type*) [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] :=
  OneFormVal 𝔤 × 𝔤 × (Fin 2 → Fin 2 → 𝔤) × (V × (Fin 2 → V)) ×
    (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)

private noncomputable def shortTimePolynomial
    (br : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤) (ac : 𝔤 →L[ℝ] V →L[ℝ] V)
    (current : V →L[ℝ] V →L[ℝ] 𝔤) (metric : V →L[ℝ] V →L[ℝ] ℝ)
    (a : ShortTimeData 𝔤 V) (c : ShortTimePoint (OneFormVal 𝔤)) (r : ShortTimePoint V) :
    OneFormVal 𝔤 × V :=
  let B := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤)
  let W := a.2.2.2.2
  let w₀ := W.1
  let w₁ := W.2.1
  let w₂ := W.2.2.1
  let w₃ := W.2.2.2.1
  let w₄ := W.2.2.2.2.1
  let w₅ := W.2.2.2.2.2
  let C (i : Fin 2) := B i c.1
  let dC (j i : Fin 2) := B i (c.2 (Pi.single j 1))
  let dR (j : Fin 2) := r.2 (Pi.single j 1)
  let H := a.2.2.2.1.1 + r.1
  let dH (j : Fin 2) := a.2.2.2.1.2 j + dR j
  let DC (j i : Fin 2) := dC j i + w₂ • br (B j a.1) (C i)
  let DH (j : Fin 2) := dH j + w₂ • ac (B j a.1) H
  (WithLp.toLp 2 (fun i => w₁ • br a.2.1 (C i) +
    (∑ j : Fin 2, ((2 : ℝ) • (w₀ • br (B j a.1) (dC j i)) +
      w₁ • br (B j a.1) (br (B j a.1) (C i)) +
      (2 : ℝ) • (w₀ • br (a.2.2.1 i j) (C j)) +
      w₃ • ((2 : ℝ) • br (C j) (DC j i) - br (C j) (DC i j)) +
      w₄ • br (C j) (br (C j) (C i)))) +
    current H (DH i + w₁ • ac (C i) H)),
    w₂ • ac a.2.1 r.1 + (∑ j : Fin 2,
      ((2 : ℝ) • ac (B j a.1) (dR j) +
        w₂ • ac (B j a.1) (ac (B j a.1) r.1) +
        (2 : ℝ) • (w₀ • ac (C j) (DH j)) +
        w₅ • ac (C j) (ac (C j) H))) - w₂ • (metric H H • H))

private noncomputable def shortTimePoly (S : YMHSetting n 𝔤 V) :=
  shortTimePolynomial S.bracket.toContinuousBilinearMap S.ρStar.toContinuousLinearMap
    ((TensorProduct.mk ℝ V V).compr₂ (bil S)).toContinuousBilinearMap (innerSL ℝ)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem contDiff_shortTimePolynomial
    (br : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤) (ac : 𝔤 →L[ℝ] V →L[ℝ] V)
    (current : V →L[ℝ] V →L[ℝ] 𝔤) (metric : V →L[ℝ] V →L[ℝ] ℝ) :
    ContDiff ℝ ∞ (fun q : ShortTimeData 𝔤 V × (ShortTimePoint (OneFormVal 𝔤) × ShortTimePoint V) =>
      shortTimePolynomial br ac current metric q.1 q.2.1 q.2.2) := by
  unfold shortTimePolynomial
  dsimp only
  apply ContDiff.prodMk
  · apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.contDiff.comp
    apply contDiff_pi.mpr
    intro i
    apply ContDiff.add
    · apply ContDiff.add
      · fun_prop
      · refine ContDiff.sum fun j _ => ?_
        fun_prop
    · fun_prop
  · apply ContDiff.sub
    · apply ContDiff.add
      · fun_prop
      · refine ContDiff.sum fun j _ => ?_
        fun_prop
    · fun_prop

private noncomputable def shortTimeScaleData (a s : ℝ) (B : Torus2 → OneFormVal 𝔤)
    (F : Torus2 → Fin 2 → Fin 2 → 𝔤) (L : Torus2 → V) (x : Torus2) :
    ShortTimeData 𝔤 V :=
  (a • B x, (a * a) • divFlat B x, (a * s) • F x,
    (a • L x, fun j => (a * s) • torusPartial j L x),
    (a, s, s / a, a * a, s * a * a, a * s))

-- For a = t^(κ/2) and s = t^(1/2), the common force weight is s * a * a.
-- The value and differential of the Higgs correction carry a and a * s.
private theorem shortTimePoly_scale (S : YMHSetting n 𝔤 V)
    {a s : ℝ} (ha : a ≠ 0) (B : Torus2 → OneFormVal 𝔤)
    (L : Torus2 → V) (x : Torus2)
    (C : ShortTimePoint (OneFormVal 𝔤)) (R : ShortTimePoint V) :
    shortTimePoly S (shortTimeScaleData a s B (curvature S B) L x)
        (C.1, s • C.2) (a • R.1, (a * s) • R.2) =
      (s * a * a) • shortTimePoly S (shortTimeScaleData 1 1 B (curvature S B) L x) C R := by
  simp only [shortTimePoly, shortTimePolynomial, shortTimeScaleData,
    one_mul, div_one, one_smul, smul_apply, Pi.smul_apply, Prod.smul_mk]
  apply Prod.ext
  · apply PiLp.ext
    intro i
    simp only [PiLp.smul_apply, Fin.sum_univ_two, smul_add, smul_sub,
      map_smul, map_add, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_apply, smul_smul]
    match_scalars
    all_goals (first | ring1 | field_simp [ha])
  · simp only [Fin.sum_univ_two, smul_add, smul_sub, map_smul, map_add, FunLike.coe_add,
      FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_apply, smul_smul]
    match_scalars
    all_goals (first | ring1 | (field_simp [ha]; all_goals ring))

private theorem shortTime_contDiff_one_jet {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (J : torusC1Submodule X) :
    ContDiff ℝ 1 (J.1.1 ∘ torusProj) := by
  refine contDiff_one_iff_fderiv.mpr ⟨fun x => (J.2 x).differentiableAt, ?_⟩
  rw [show fderiv ℝ (J.1.1 ∘ torusProj) = fun x => J.1.2 (torusProj x) from
    funext fun x => (J.2 x).fderiv]
  exact J.1.2.continuous.comp torusProj_isOpenQuotientMap.continuous

private theorem shortTime_partial_add {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : Torus2 → X} (hf : ContDiff ℝ 1 (f ∘ torusProj))
    (hg : ContDiff ℝ 1 (g ∘ torusProj)) (j : Fin 2) (x : Torus2) :
    torusPartial j (f + g) x = torusPartial j f x + torusPartial j g x := by
  let A : X × X →L[ℝ] X := ContinuousLinearMap.fst ℝ X X + ContinuousLinearMap.snd ℝ X X
  have h := torusPartial_clm_comp A (f := fun y => (f y, g y)) (hf.prodMk hg) j x
  rw [torusPartial_prodMk hf hg] at h
  exact h

private theorem shortTimePoly_raw (S : YMHSetting n 𝔤 V)
    (B : Torus2 → OneFormVal 𝔤) {L : Torus2 → V} (hL : ContDiff ℝ 1 (L ∘ torusProj))
    (C : torusC1Submodule (OneFormVal 𝔤)) (R : torusC1Submodule V) (x : Torus2) :
    shortTimePoly S (shortTimeScaleData 1 1 B (curvature S B) L x)
      (C.1.1 x, C.1.2 x) (R.1.1 x, R.1.2 x) =
    (shortTimeConnectionFlatForce S B C.1.1 (L + R.1.1) x,
      shortTimeHiggsFlatForce S B C.1.1 R.1.1 (L + R.1.1) x) := by
  have hmetric (v : V) : (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) v v = ‖v‖ ^ 2 :=
    real_inner_self_eq_norm_sq v
  have hpart (j i : Fin 2) :
      torusPartial j (fun y => C.1.1 y i) x = C.1.2 x (Pi.single j 1) i := by
    rw [show (fun y => C.1.1 y i) =
      fun y => PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i (C.1.1 y) from rfl,
      torusPartial_clm_comp _ (shortTime_contDiff_one_jet C),
      torusPartial_eq_torusC1Submodule_snd]
    rfl
  have hH (j : Fin 2) :
      torusPartial j (L + (R.1.1 : Torus2 → V)) x =
        torusPartial j L x + R.1.2 x (Pi.single j 1) := by
    rw [shortTime_partial_add hL (shortTime_contDiff_one_jet R),
      torusPartial_eq_torusC1Submodule_snd]
  have hbrDiv (z : 𝔤) : S.bracket (divFlat B x) z =
      ∑ j, S.bracket (torusPartial j (fun y => B y j) x) z := by
    simp only [divFlat, map_sum, LinearMap.sum_apply]
  have hactDiv (z : V) : S.ρStar (divFlat B x) z =
      ∑ j, S.ρStar (torusPartial j (fun y => B y j) x) z := by
    simp only [divFlat, map_sum, sum_apply]
  have hCurrent (i : Fin 2) :
      covD (higgsAct S) (B + C.1.1) i (L + R.1.1) x =
        torusPartial i L x + R.1.2 x (Pi.single i 1) +
          S.ρStar (B x i) (L x + R.1.1 x) + S.ρStar (C.1.1 x i) (L x + R.1.1 x) := by
    simp only [covD, higgsAct, hH, LinearMap.comp_apply, ContinuousLinearMap.coeLM_apply,
      Pi.add_apply, PiLp.add_apply, map_add, LinearMap.add_apply]
    simp only [ContinuousLinearMap.coe_coe]
    abel
  apply Prod.ext
  · apply PiLp.ext
    intro i
    simp only [shortTimeConnectionFlatForce, deterministicHiggsCurrent]
    change _ = ((backgroundFlatForcing S B C.1.1 x) i +
      bil S ((L x + R.1.1 x) ⊗ₜ[ℝ] covD (higgsAct S) (B + C.1.1) i (L + R.1.1) x))
    rw [hCurrent]
    simp only [shortTimePoly, shortTimePolynomial, shortTimeScaleData,
      backgroundFlatForcing, backgroundDeturckForce, covLapCurvFirstOrder_apply,
      covLapCurvZerothOrder_apply, covLapFirstOrder, covLapZerothOrder, covD,
      one_mul, div_one, one_smul, PiLp.proj_apply,
      LinearMap.toContinuousBilinearMap_apply, LinearMap.coe_toContinuousLinearMap',
      LinearMap.compr₂_apply, TensorProduct.mk_apply, ContinuousLinearMap.comp_apply,
      PiLp.add_apply, add_apply, smul_apply, hpart, torusPartial_eq_torusC1Submodule_snd,
      hbrDiv, Fin.sum_univ_two]
    abel
  · simp only [shortTimePoly, shortTimePolynomial, shortTimeScaleData,
      shortTimeHiggsFlatForce, deterministicHiggsForce, covLapFirstOrder, covLapZerothOrder,
      covD, one_mul, div_one, one_smul,
      PiLp.proj_apply, LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.comp_apply,
      LinearMap.comp_apply, ContinuousLinearMap.coeLM_apply, ContinuousLinearMap.coe_coe,
      Pi.add_apply, add_apply, smul_apply,
      hmetric, hH, torusPartial_eq_torusC1Submodule_snd, hactDiv, Fin.sum_univ_two]
    abel

private theorem shortTime_linearFlatBounds (S : YMHSetting n 𝔤 V)
    {κ T A M : ℝ} (hκ : κ ≤ 1) (hT₁ : T ≤ 1)
    (hA : 0 ≤ A)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {v : ℝ → Torus2 → V}
    (hB : ∀ t ∈ Ioc 0 T, ∀ x, t ^ (κ / 2) * ‖B t x‖ ≤ A)
    (hv : ∀ t ∈ Ioc 0 T, ∀ x, t ^ (κ / 2) * ‖v t x‖ ≤ M ∧
      ∀ j, t ^ ((1 + κ) / 2) * ‖covD (higgsAct S) (B t) j (v t) x‖ ≤ M) :
    ∀ t ∈ Ioc 0 T, ∀ x j, t ^ ((1 + κ) / 2) * ‖torusPartial j (v t) x‖ ≤
      M + ‖S.ρStar.toContinuousLinearMap‖ * A * M := by
  intro t ht x j
  let p := κ / 2
  let q := (1 + κ) / 2
  let act := S.ρStar.toContinuousLinearMap
  let W := t ^ (q - (p + p))
  have hW₀ : 0 ≤ W := Real.rpow_nonneg ht.1.le _
  have hW₁ : W ≤ 1 := Real.rpow_le_one ht.1.le (ht.2.trans hT₁) (by dsimp [p, q]; linarith)
  let a := t ^ p • B t x j
  let u := t ^ p • v t x
  have ha : ‖a‖ ≤ A := by
    rw [show a = t ^ p • B t x j from rfl, norm_smul, Real.norm_of_nonneg
      (Real.rpow_nonneg ht.1.le _)]
    exact (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (B t x) j)
      (Real.rpow_nonneg ht.1.le _)).trans (hB t ht x)
  have hu : ‖u‖ ≤ M := by
    rw [show u = t ^ p • v t x from rfl, norm_smul, Real.norm_of_nonneg
      (Real.rpow_nonneg ht.1.le _)]
    exact (hv t ht x).1
  have hScale : W • act a u = t ^ q • act (B t x j) (v t x) := by
    have hs : W * (t ^ p * t ^ p) = t ^ q := by
      dsimp only [W]
      rw [← Real.rpow_add ht.1, ← Real.rpow_add ht.1, sub_add_cancel]
    simp only [a, u, map_smul, smul_apply, smul_smul, hs]
  have he : t ^ q • torusPartial j (v t) x =
      t ^ q • covD (higgsAct S) (B t) j (v t) x - W • act a u := by
    rw [hScale]
    change _ = t ^ q • (torusPartial j (v t) x + act (B t x j) (v t x)) - _
    rw [smul_add, add_sub_cancel_right]
  have hAction : ‖W • act a u‖ ≤ ‖act‖ * A * M := by
    rw [norm_smul, Real.norm_of_nonneg hW₀]
    exact (mul_le_of_le_one_left (norm_nonneg _) hW₁).trans
      ((act.le_opNorm₂ a u).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left ha (ContinuousLinearMap.opNorm_nonneg act))
          hu (norm_nonneg _) (mul_nonneg (ContinuousLinearMap.opNorm_nonneg act) hA)))
  change t ^ q * ‖torusPartial j (v t) x‖ ≤ _
  rw [← Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le q), ← norm_smul, he]
  refine (norm_sub_le _ _).trans (add_le_add ?_ hAction)
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
  exact (hv t ht x).2 j

private theorem exists_shortTime_dataBound (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1)
    {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {L Lreg : ℝ → Torus2 → V} (hB : IsDeterministicBackground S κ T B₀ B)
    (hL : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => L z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hLreg : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => Lreg z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hLfin : deterministicContinuityNorm (higgsAct S) B T κ L < ⊤)
    (hLregfin : deterministicContinuityNorm (higgsAct S) B T κ Lreg < ⊤) :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ t ∈ Ioc 0 T, ∀ x,
      ‖shortTimeScaleData (t ^ (κ / 2)) (t ^ (1 / 2 : ℝ)) (B t)
        (curvature S (B t)) ((L + Lreg) t) x‖ ≤ P := by
  have hFlow := hB.1.2.1
  have hDivF := exists_shortTime_covDivBound S hB
  obtain ⟨A, hA₀, hA⟩ := exists_weighted_norm_ymFlow hκ hT hFlow hDivF
  obtain ⟨D, hD₀, hD⟩ := exists_weighted_norm_divFlat_ymFlow hκ hT hFlow hDivF
  obtain ⟨F, hF₀, hF⟩ := exists_shortTime_curvatureBound S hB
  let M := (deterministicContinuityNorm (higgsAct S) B T κ L).toReal
  let N := (deterministicContinuityNorm (higgsAct S) B T κ Lreg).toReal
  let K := ‖S.ρStar.toContinuousLinearMap‖ * A
  have hM₀ : 0 ≤ M := ENNReal.toReal_nonneg
  have hN₀ : 0 ≤ N := ENNReal.toReal_nonneg
  have hK₀ : 0 ≤ K := mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) hA₀
  have hM := shortTime_linearCovBounds S hT hFlow.1 hL hLfin
  have hN := shortTime_linearCovBounds S hT hFlow.1 hLreg hLregfin
  have hMP := shortTime_linearFlatBounds S (by linarith) hT₁ hA₀ hA hM
  have hNP := shortTime_linearFlatBounds S (by linarith) hT₁ hA₀ hA hN
  let P := 1 + A + D + F + M + N + K * M + K * N
  have hP : 1 ≤ P := by dsimp [P]; linarith [mul_nonneg hK₀ hM₀, mul_nonneg hK₀ hN₀]
  refine ⟨P, hP, fun t ht x => ?_⟩
  let a := t ^ (κ / 2)
  let s := t ^ (1 / 2 : ℝ)
  have ha : 0 ≤ a := Real.rpow_nonneg ht.1.le _
  have hs : 0 ≤ s := Real.rpow_nonneg ht.1.le _
  have ha₁ : a ≤ 1 := Real.rpow_le_one ht.1.le (ht.2.trans hT₁) (by positivity)
  have hs₁ : s ≤ 1 := Real.rpow_le_one ht.1.le (ht.2.trans hT₁) (by norm_num)
  have hq : a * s = t ^ ((1 + κ) / 2) := by
    dsimp [a, s]
    rw [← Real.rpow_add ht.1]
    congr 1
    ring
  have hd : a * a = t ^ κ := by
    dsimp [a]
    rw [← Real.rpow_add ht.1]
    congr 1
    ring
  have hda : s / a ≤ 1 := by
    dsimp [a, s]
    rw [← Real.rpow_sub ht.1]
    exact Real.rpow_le_one ht.1.le (ht.2.trans hT₁) (by linarith)
  simp only [shortTimeScaleData, Prod.norm_def, max_le_iff]
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg ha]
    exact (hA t ht x).trans (by dsimp [P]; linarith [mul_nonneg hK₀ hM₀, mul_nonneg hK₀ hN₀])
  · rw [norm_smul, hd, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    exact (hD t ht x).trans (by dsimp [P]; linarith [mul_nonneg hK₀ hM₀, mul_nonneg hK₀ hN₀])
  · apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans hP)).2
    intro i
    apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans hP)).2
    intro j
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul, hq, Real.norm_of_nonneg
      (Real.rpow_nonneg ht.1.le _)]
    exact (hF t ht x i j).trans (by dsimp [P]; linarith [mul_nonneg hK₀ hM₀, mul_nonneg hK₀ hN₀])
  · rw [norm_smul, Real.norm_of_nonneg ha, Pi.add_apply, Pi.add_apply]
    calc
      _ ≤ a * (‖L t x‖ + ‖Lreg t x‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) ha
      _ ≤ M + N := by rw [mul_add]; exact add_le_add (hM t ht x).1 (hN t ht x).1
      _ ≤ P := by dsimp [P]; linarith [mul_nonneg hK₀ hM₀, mul_nonneg hK₀ hN₀]
  · apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans hP)).2
    intro j
    rw [norm_smul, hq, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    change _ * ‖torusPartial j (L t + Lreg t) x‖ ≤ _
    rw [shortTime_partial_add (contDiff_torusLift_slice (hL.of_le (by simp)) ht)
      (contDiff_torusLift_slice (hLreg.of_le (by simp)) ht)]
    calc
      _ ≤ t ^ ((1 + κ) / 2) * (‖torusPartial j (L t) x‖ + ‖torusPartial j (Lreg t) x‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_nonneg ht.1.le _)
      _ ≤ (M + K * M) + (N + K * N) := by
        rw [mul_add]
        exact add_le_add (hMP t ht x j) (hNP t ht x j)
      _ ≤ P := by dsimp only [P]; linarith
  · rw [Real.norm_of_nonneg ha]
    exact ha₁.trans hP
  · rw [Real.norm_of_nonneg hs]
    exact hs₁.trans hP
  · rw [Real.norm_of_nonneg (div_nonneg hs ha)]
    exact hda.trans hP
  · rw [Real.norm_of_nonneg (mul_nonneg ha ha)]
    exact (mul_le_of_le_one_left ha ha₁).trans (ha₁.trans hP)
  · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hs ha) ha)]
    exact (mul_le_of_le_one_left ha ((mul_le_of_le_one_left ha hs₁).trans ha₁)).trans
      (ha₁.trans hP)
  · rw [Real.norm_of_nonneg (mul_nonneg ha hs)]
    exact (mul_le_of_le_one_left hs ha₁).trans (hs₁.trans hP)

private theorem contDiffOn_shortTime_partial {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {T : ℝ} {v : ℝ → Torus2 → X}
    (hv : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => v z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) (j : Fin 2) :
    ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => torusPartial j (v z.1) (torusProj z.2))
      (Ioc 0 T ×ˢ univ) := by
  intro z hz
  have hhalf := half_lt_self hz.1.1
  have hsub : Icc (z.1 / 2) T ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
    prod_mono (fun _ h => ⟨(half_pos hz.1.1).trans_le h.1, h.2⟩) Subset.rfl
  have hc := contDiffOn_torusPartial_lift (f := v) (hhalf.trans_le hz.1.2)
    (m := (⊤ : ℕ∞)) (by simpa only [ENat.coe_top_add_one] using hv.mono hsub) j
  apply (hc z ⟨⟨hhalf.le, hz.1.2⟩, mem_univ _⟩).mono_of_mem_nhdsWithin
  filter_upwards [nhdsWithin_le_nhds (continuous_fst.continuousAt.preimage_mem_nhds
    (Ici_mem_nhds hhalf)), self_mem_nhdsWithin] with q hq hq'
  exact ⟨⟨hq, hq'.1.2⟩, mem_univ _⟩

private theorem contDiffOn_shortTimeScaleData (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} {L : ℝ → Torus2 → V} {a s : ℝ → ℝ}
    (hB : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hL : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => L z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (ha : ContDiffOn ℝ ∞ a (Ioc 0 T)) (hs : ContDiffOn ℝ ∞ s (Ioc 0 T))
    (ha₀ : ∀ t ∈ Ioc 0 T, a t ≠ 0) :
    ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) =>
      shortTimeScaleData (a z.1) (s z.1) (B z.1) (curvature S (B z.1)) (L z.1)
        (torusProj z.2)) (Ioc 0 T ×ˢ univ) := by
  let D := Ioc (0 : ℝ) T ×ˢ (univ : Set (Fin 2 → ℝ))
  have a' : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => a z.1) D :=
    ha.comp contDiff_fst.contDiffOn fun _ hz => hz.1
  have s' : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => s z.1) D :=
    hs.comp contDiff_fst.contDiffOn fun _ hz => hz.1
  refine (a'.smul hB).prodMk ?_
  have hlift (z : ℝ × (Fin 2 → ℝ)) (hz : z ∈ D) :
      Icc (z.1 / 2) T ×ˢ (univ : Set (Fin 2 → ℝ)) ∈ 𝓝[D] z := by
    filter_upwards [nhdsWithin_le_nhds (continuous_fst.continuousAt.preimage_mem_nhds
      (Ici_mem_nhds (half_lt_self hz.1.1))), self_mem_nhdsWithin] with q hq hq'
    exact ⟨⟨hq, hq'.1.2⟩, mem_univ _⟩
  have hsub (z : ℝ × (Fin 2 → ℝ)) (hz : z ∈ D) :
      Icc (z.1 / 2) T ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ D :=
    prod_mono (fun _ h => ⟨(half_pos hz.1.1).trans_le h.1, h.2⟩) Subset.rfl
  have hd : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => divFlat (B z.1) (torusProj z.2)) D := by
    unfold divFlat
    refine ContDiffOn.sum fun j _ => ?_
    exact contDiffOn_shortTime_partial (v := fun t x => B t x j)
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp_contDiffOn hB) j
  have hF : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => curvature S (B z.1) (torusProj z.2))
      D := by
    refine contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j z hz => ?_
    have hhalf := half_lt_self hz.1.1
    have hc := contDiffOn_curvature_torusLift S (B := B) (hhalf.trans_le hz.1.2)
      (m := (⊤ : ℕ∞)) (by simpa only [ENat.coe_top_add_one] using hB.mono (hsub z hz)) i j
    exact (hc z ⟨⟨hhalf.le, hz.1.2⟩, mem_univ _⟩).mono_of_mem_nhdsWithin (hlift z hz)
  have hAS := a'.mul s'
  have hAA := a'.mul a'
  refine (hAA.smul hd).prodMk ((hAS.smul hF).prodMk ?_)
  refine ((a'.smul hL).prodMk
    (contDiffOn_pi.mpr fun j => hAS.smul (contDiffOn_shortTime_partial hL j))).prodMk ?_
  exact a'.prodMk (s'.prodMk ((s'.div a' (fun z hz => ha₀ z.1 hz.1)).prodMk
    (hAA.prodMk (((s'.mul a').mul a').prodMk hAS))))

private theorem exists_shortTime_forceMap (S : YMHSetting n 𝔤 V)
    {T β b K : ℝ} (hb : β < b) (hT₁ : T ≤ 1) (hK : 1 ≤ K)
    (bg : ℝ → Torus2 → ShortTimeData 𝔤 V)
    (hbg : Continuous (fun q : Ioc (0 : ℝ) T × Torus2 => bg q.1 q.2))
    (hbound : ∀ t ∈ Ioc 0 T, ∀ x, ‖bg t x‖ ≤ K) :
    ∃ N : C(Icc 0 T × (TorusJetFields (OneFormVal 𝔤) × TorusJetFields V),
          C(Torus2, OneFormVal 𝔤) × C(Torus2, V)),
      ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
        (∀ t z, ‖z‖ ≤ 1 → ‖N (t, z)‖ ≤ M) ∧
        (∀ t z w, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → ‖N (t, z) - N (t, w)‖ ≤ L * ‖z - w‖) ∧
        ∀ (t : Icc 0 T) z, 0 < (t : ℝ) → ‖z‖ ≤ 1 → ∀ x : Torus2,
          ((N (t, z)).1 x, (N (t, z)).2 x) = (t : ℝ) ^ (b - β) •
            shortTimePoly S (bg t x) (z.1.1 x, z.1.2 x) (z.2.1 x, z.2.2 x) := by
  let I := Ioc (0 : ℝ) T
  let Z := TorusJetFields (OneFormVal 𝔤) × TorusJetFields V
  let X := ShortTimePoint (OneFormVal 𝔤) × ShortTimePoint V
  let P := ShortTimeData 𝔤 V
  let Ψ (p : P × X) := shortTimePoly S p.1 p.2.1 p.2.2
  have hΨ : ContDiff ℝ ∞ Ψ := contDiff_shortTimePolynomial _ _ _ _
  let D := Metric.closedBall (0 : P × X) K
  have hD : IsCompact D := isCompact_closedBall _ _
  obtain ⟨M₀, hM₀⟩ := hD.exists_bound_of_continuousOn hΨ.continuous.continuousOn
  let M := max 0 M₀
  have hM : 0 ≤ M := le_max_left _ _
  obtain ⟨Q, hQ⟩ := hΨ.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall _ _) hD
  let ev (z : Z) (x : Torus2) : X := ((z.1.1 x, z.1.2 x), (z.2.1 x, z.2.2 x))
  have hev (z : Z) (x : Torus2) : ‖ev z x‖ ≤ ‖z‖ :=
    max_le_max (max_le_max (z.1.1.norm_coe_le_norm x) (z.1.2.norm_coe_le_norm x))
      (max_le_max (z.2.1.norm_coe_le_norm x) (z.2.2.norm_coe_le_norm x))
  have hevC : Continuous (fun q : Z × Torus2 => ev q.1 q.2) := by
    unfold ev
    apply Continuous.prodMk
    · exact ((continuous_fst.comp (continuous_fst.comp continuous_fst)).eval continuous_snd).prodMk
        ((continuous_snd.comp (continuous_fst.comp continuous_fst)).eval continuous_snd)
    · exact ((continuous_fst.comp (continuous_snd.comp continuous_fst)).eval continuous_snd).prodMk
        ((continuous_snd.comp (continuous_snd.comp continuous_fst)).eval continuous_snd)
  have hp (t : I) (z : Z) (hz : ‖z‖ ≤ 1) (x : Torus2) : (bg t x, ev z x) ∈ D := by
    change (bg t x, ev z x) ∈ Metric.closedBall (0 : P × X) K
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le (hbound t t.2 x) ((hev z x).trans (hz.trans hK))
  let φ (q : (I × Z) × Torus2) :=
    (q.1.1 : ℝ) ^ (-β) • Ψ (bg q.1.1 q.2, ev q.1.2 q.2)
  have hφ : Continuous φ := by
    refine ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).rpow_const
      (fun q => Or.inl q.1.1.2.1.ne')).smul (hΨ.continuous.comp ?_)
    exact (hbg.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
      (hevC.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  let c : C(I × Z, C(Torus2, OneFormVal 𝔤)) :=
    (⟨fun q => (φ q).1, hφ.fst⟩ : C((I × Z) × Torus2, OneFormVal 𝔤)).curry
  let r : C(I × Z, C(Torus2, V)) :=
    (⟨fun q => (φ q).2, hφ.snd⟩ : C((I × Z) × Torus2, V)).curry
  let A (q : ℝ × Z) :=
    if ht : q.1 ∈ I then (c (⟨q.1, ht⟩, q.2), r (⟨q.1, ht⟩, q.2)) else 0
  have hA : ContinuousOn A (Ioc 0 T ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let i (q : ↑(Ioc (0 : ℝ) T ×ˢ (univ : Set Z))) : I × Z := (⟨q.1.1, q.2.1⟩, q.1.2)
    have hi : Continuous i := (continuous_fst.comp continuous_subtype_val).subtype_mk _
      |>.prodMk (continuous_snd.comp continuous_subtype_val)
    apply ((c.continuous.prodMk r.continuous).comp hi).congr
    intro q
    change (c (i q), r (i q)) = A q
    symm
    exact dite_eq_left (show (q.1.1 : ℝ) ∈ I from q.2.1)
  have hAn (t : ℝ) (ht : t ∈ I) (z : Z) (hz : ‖z‖ ≤ 1) : ‖A (t, z)‖ ≤ M * t ^ (-β) := by
    let q : I := ⟨t, ht⟩
    change ‖A (t, z)‖ ≤ _
    rw [show A (t, z) = (c (q, z), r (q, z)) from dite_eq_left ht, Prod.norm_def]
    have hpt (x : Torus2) : ‖φ ((q, z), x)‖ ≤ M * t ^ (-β) := by
      change ‖t ^ (-β) • Ψ (bg t x, ev z x)‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
      exact (mul_le_mul_of_nonneg_left ((hM₀ _ (hp q z hz x)).trans (le_max_right 0 M₀))
        (Real.rpow_nonneg ht.1.le _)).trans_eq (mul_comm _ _)
    have h₀ := mul_nonneg hM (Real.rpow_nonneg ht.1.le (-β))
    exact max_le ((ContinuousMap.norm_le _ h₀).2 fun x => (le_max_left ..).trans (hpt x))
      ((ContinuousMap.norm_le _ h₀).2 fun x => (le_max_right ..).trans (hpt x))
  have hAl (t : ℝ) (ht : t ∈ I) (z w : Z) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
      ‖A (t, z) - A (t, w)‖ ≤ ((Q : ℝ) * t ^ (-β)) * ‖z - w‖ := by
    let q : I := ⟨t, ht⟩
    rw [show A (t, z) = (c (q, z), r (q, z)) from dite_eq_left ht,
      show A (t, w) = (c (q, w), r (q, w)) from dite_eq_left ht, Prod.norm_def]
    have hpt (x : Torus2) :
        ‖φ ((q, z), x) - φ ((q, w), x)‖ ≤ ((Q : ℝ) * t ^ (-β)) * ‖z - w‖ := by
      have hh := hQ.dist_le_mul _ (hp q z hz x) _ (hp q w hw x)
      rw [dist_eq_norm, dist_eq_norm] at hh
      change ‖Ψ (bg t x, ev z x) - Ψ (bg t x, ev w x)‖ ≤
        (Q : ℝ) * max ‖bg t x - bg t x‖ ‖ev z x - ev w x‖ at hh
      rw [sub_self, norm_zero, max_eq_right (norm_nonneg _)] at hh
      change ‖t ^ (-β) • Ψ (bg t x, ev z x) - t ^ (-β) • Ψ (bg t x, ev w x)‖ ≤ _
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
      calc
        _ ≤ t ^ (-β) * ((Q : ℝ) * ‖z - w‖) :=
          mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left (hev (z - w) x) Q.2))
            (Real.rpow_nonneg ht.1.le _)
        _ = _ := by ring
    have h₀ : 0 ≤ ((Q : ℝ) * t ^ (-β)) * ‖z - w‖ :=
      mul_nonneg (mul_nonneg Q.2 (Real.rpow_nonneg ht.1.le _)) (norm_nonneg _)
    exact max_le ((ContinuousMap.norm_le _ h₀).2 fun x => (le_max_left ..).trans (hpt x))
      ((ContinuousMap.norm_le _ h₀).2 fun x => (le_max_right ..).trans (hpt x))
  obtain ⟨N, _, hN, hNb, hNl⟩ := exists_shortTime_weightedForce hb hM Q.2 A hA hAn hAl
  have hpow (t : Icc 0 T) : (t : ℝ) ^ (b - β) ≤ 1 :=
    Real.rpow_le_one t.2.1 (t.2.2.trans hT₁) (sub_nonneg.mpr hb.le)
  refine ⟨N, M, Q, hM, Q.2, fun t z _ =>
    (hNb t z).trans (mul_le_of_le_one_right hM (hpow t)), ?_, ?_⟩
  · intro t z w hz hw
    exact (hNl t z w hz hw).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right Q.2 (hpow t)) (norm_nonneg _))
  · intro t z ht hz x
    rw [hN t z ht hz]
    have hAeq : A (t, z) = (c (⟨t, ht, t.2.2⟩, z), r (⟨t, ht, t.2.2⟩, z)) :=
      dite_eq_left (show (t : ℝ) ∈ I from ⟨ht, t.2.2⟩)
    rw [hAeq]
    change (t : ℝ) ^ b • φ ((⟨t, ht, t.2.2⟩, z), x) = _
    rw [show φ ((⟨t, ht, t.2.2⟩, z), x) = (t : ℝ) ^ (-β) •
      Ψ (bg t x, ev z x) from rfl, smul_smul, ← Real.rpow_add ht, ← sub_eq_add_neg]

private theorem shortTime_jet_project
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (P : X →L[ℝ] Y)
    (J : torusC1Submodule X) (K : torusC1Submodule Y)
    (h : ∀ x, P (J.1.1 x) = K.1.1 x) (x : Torus2) :
    P.comp (J.1.2 x) = K.1.2 x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hD := P.hasFDerivAt.comp y (J.2 y)
  rw [show (⇑P ∘ (J.1.1 ∘ torusProj)) = K.1.1 ∘ torusProj
    from funext fun z => h (torusProj z)] at hD
  exact hD.unique (K.2 y)

private theorem shortTime_classical_pair (S : YMHSetting n 𝔤 V)
    {U b : ℝ} (hU : 0 < U) (hU₁ : U ≤ 1) (hb : b < 1)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {L : ℝ → Torus2 → V}
    (hB : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Ioc 0 U ×ˢ univ))
    (hL : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => L z.1 (torusProj z.2))
      (Ioc 0 U ×ˢ univ))
    (f : C(Icc 0 U, C(Torus2, OneFormVal 𝔤))) (g : C(Icc 0 U, C(Torus2, V)))
    (hForce : ∀ t ∈ Ioc 0 U, ∀ x,
      let C := roughFlatJetDuhamel hU.le b f t
      let R := roughFlatJetDuhamel hU.le b g t
      (roughHeatUnweight hU.le b f t x, roughHeatUnweight hU.le b g t x) =
        shortTimePoly S (shortTimeScaleData 1 1 (B t) (curvature S (B t)) (L t) x)
          (C.1.1 x, C.1.2 x) (R.1.1 x, R.1.2 x)) :
    let C (t : ℝ) : Torus2 → OneFormVal 𝔤 := (roughFlatJetDuhamel hU.le b f t).1.1
    let R (t : ℝ) : Torus2 → V := (roughFlatJetDuhamel hU.le b g t).1.1
    IsClassicalSolOn (fun t v x =>
      flatLap v x + shortTimeConnectionFlatForce S (B t) (C t) ((L + R) t) x) (Ioc 0 U) C ∧
    IsClassicalSolOn (fun t v x =>
      flatLap v x + shortTimeHiggsFlatForce S (B t) (C t) (R t) ((L + R) t) x) (Ioc 0 U) R := by
  intro C R
  let E := OneFormVal 𝔤 × V
  let p := ContinuousLinearMap.fst ℝ (OneFormVal 𝔤) V
  let q := ContinuousLinearMap.snd ℝ (OneFormVal 𝔤) V
  let bg (t : ℝ) (x : Torus2) := shortTimeScaleData 1 1 (B t) (curvature S (B t)) (L t) x
  have hbg := contDiffOn_shortTimeScaleData S hB hL
    (a := fun _ => 1) (s := fun _ => 1) contDiffOn_const contDiffOn_const (fun _ _ => one_ne_zero)
  let Ψ (z : ShortTimeData 𝔤 V × ShortTimePoint E) :=
    shortTimePoly S z.1 (p z.2.1, p.comp z.2.2) (q z.2.1, q.comp z.2.2)
  have hΨ : ContDiff ℝ ∞ Ψ := by
    let i (z : ShortTimeData 𝔤 V × ShortTimePoint E) :=
      (z.1, (p z.2.1, p.comp z.2.2), (q z.2.1, q.comp z.2.2))
    have hi : ContDiff ℝ ∞ i := by
      apply ContDiff.prodMk contDiff_fst
      apply ContDiff.prodMk
      · exact (p.contDiff.comp (contDiff_fst.comp contDiff_snd)).prodMk
          (contDiff_const.clm_comp (contDiff_snd.comp contDiff_snd))
      · exact (q.contDiff.comp (contDiff_fst.comp contDiff_snd)).prodMk
          (contDiff_const.clm_comp (contDiff_snd.comp contDiff_snd))
    exact (contDiff_shortTimePolynomial S.bracket.toContinuousBilinearMap
      S.ρStar.toContinuousLinearMap
      ((TensorProduct.mk ℝ V V).compr₂ (bil S)).toContinuousBilinearMap (innerSL ℝ)).comp hi
  let F : C(Icc 0 U, C(Torus2, E)) := ⟨fun t => (f t).prodMk (g t),
    ContinuousMap.continuous_of_continuous_uncurry _
      (((f.continuous.comp continuous_fst).eval continuous_snd).prodMk
        ((g.continuous.comp continuous_fst).eval continuous_snd))⟩
  let J (t : ℝ) := roughFlatJetDuhamel hU.le b F t
  have hp (t : ℝ) (ht : t ∈ Ioc 0 U) (x : Torus2) : p ((J t).1.1 x) = C t x :=
    map_roughFlatJetDuhamel_shortTime_value hU.le hU₁ hb ht p F f (fun _ _ => rfl) x
  have hq (t : ℝ) (ht : t ∈ Ioc 0 U) (x : Torus2) : q ((J t).1.1 x) = R t x :=
    map_roughFlatJetDuhamel_shortTime_value hU.le hU₁ hb ht q F g (fun _ _ => rfl) x
  have hP (t : ℝ) (ht : t ∈ Ioc 0 U) (x : Torus2) :
      Ψ (bg t x, (J t).1.1 x, (J t).1.2 x) =
        shortTimePoly S (bg t x)
          (C t x, (roughFlatJetDuhamel hU.le b f t).1.2 x)
          (R t x, (roughFlatJetDuhamel hU.le b g t).1.2 x) := by
    simp only [Ψ, hp t ht, hq t ht, shortTime_jet_project p _ _ (hp t ht),
      shortTime_jet_project q _ _ (hq t ht)]
  have hF (t : ℝ) (ht : t ∈ Ioc 0 U) (x : Torus2) :
      roughHeatUnweight hU.le b F t x = Ψ (bg t x, (J t).1.1 x, (J t).1.2 x) := by
    rw [hP t ht x, ← hForce t ht x]
    simp only [roughHeatUnweight, ContinuousMap.smul_apply]
    rw [IccExtend_of_mem hU.le F (Ioc_subset_Icc_self ht),
      IccExtend_of_mem hU.le f (Ioc_subset_Icc_self ht),
      IccExtend_of_mem hU.le g (Ioc_subset_Icc_self ht)]
    rfl
  have hJ := isClassicalSolOn_shortTime_of_roughFlatJetDuhamel hU hU₁ hb Ψ hΨ bg hbg F hF
  have hRaw (t : ℝ) (ht : t ∈ Ioc 0 U) (x : Torus2) :
      Ψ (bg t x, (J t).1.1 x, (J t).1.2 x) =
        (shortTimeConnectionFlatForce S (B t) (C t) ((L + R) t) x,
          shortTimeHiggsFlatForce S (B t) (C t) (R t) ((L + R) t) x) :=
    (hP t ht x).trans (shortTimePoly_raw S (B t)
      (contDiff_torusLift_slice (hL.of_le (by simp)) ht) _ _ x)
  exact ⟨isClassicalSolOn_shortTime_map_flat p hJ hp
    (fun t ht x => congrArg Prod.fst (hRaw t ht x)),
    isClassicalSolOn_shortTime_map_flat q hJ hq (fun t ht x => congrArg Prod.snd (hRaw t ht x))⟩

/-- Internal (L6921). A weighted fixed point for the two flat corrections, with
classical regularity on the positive slab of the fixed point. -/
theorem exists_shortTime_deterministicFlatCorrections (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {L Lreg : ℝ → Torus2 → V} {H₀ Hrough₀ : TestDual V}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1)
    (hB : IsDeterministicBackground S κ T B₀ B)
    (hL : IsCovHeatPropagation (higgsAct S) κ T B Hrough₀ L)
    (hLreg : IsCovHeatPropagation (higgsAct S) κ T B (H₀ - Hrough₀) Lreg)
    (hLfin : deterministicContinuityNorm (higgsAct S) B T κ L < ⊤)
    (hLregfin : deterministicContinuityNorm (higgsAct S) B T κ Lreg < ⊤) :
    ∃ b ∈ Ioo (1 / 2 + κ) 1, ∃ U : Ioc 0 T,
      ∃ f : C(Icc 0 (U : ℝ), C(Torus2, OneFormVal 𝔤)),
      ∃ g : C(Icc 0 (U : ℝ), C(Torus2, V)),
        let JC (t : ℝ) := roughFlatJetDuhamel U.2.1.le b f t
        let JR (t : ℝ) := roughFlatJetDuhamel U.2.1.le b g t
        let C (t : ℝ) : Torus2 → OneFormVal 𝔤 := (JC t).1.1
        let R (t : ℝ) : Torus2 → V := (JR t).1.1
        let H := L + Lreg + R
        IsClassicalSolOn (fun t v x =>
          flatLap v x + shortTimeConnectionFlatForce S (B t) (C t) (H t) x)
          (Ioc 0 (U : ℝ)) C ∧
        IsClassicalSolOn (fun t v x =>
          flatLap v x + shortTimeHiggsFlatForce S (B t) (C t) (R t) (H t) x)
          (Ioc 0 (U : ℝ)) R ∧
        ∀ t ∈ Ioc 0 (U : ℝ),
          ‖(roughJetWeight 0 t (JC t), roughJetWeight (κ / 2) t (JR t))‖ ≤ 1 := by
  let p := κ / 2
  let β := 1 / 2 + κ
  let b := (β + 1) / 2
  have hβ : β < 1 := by dsimp [β]; linarith
  have hbb : β < b := by dsimp [b]; linarith
  have hb : b < 1 := by dsimp [b]; linarith
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hBs := hB.1.2.1.1
  have hLs : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => (L + Lreg) z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ) := hL.1.1.add hLreg.1.1
  let bg (t : ℝ) (x : Torus2) :=
    shortTimeScaleData (t ^ p) (t ^ (1 / 2 : ℝ)) (B t) (curvature S (B t)) ((L + Lreg) t) x
  have hpow (k : ℝ) : ContDiffOn ℝ ∞ (fun t : ℝ => t ^ k) (Ioc 0 T) :=
    fun _ ht => (Real.contDiffAt_rpow_const_of_ne ht.1.ne').contDiffWithinAt
  have hbg := contDiffOn_shortTimeScaleData S hBs hLs (hpow p) (hpow (1 / 2))
    (fun _ ht => (Real.rpow_pos_of_pos ht.1 _).ne')
  obtain ⟨K, hK, hKbg⟩ :=
    exists_shortTime_dataBound S hκ hκ' hT hT₁ hB hL.1.1 hLreg.1.1 hLfin hLregfin
  obtain ⟨N, M, D, hM, hD, hN, hLip, hNForce⟩ :=
    exists_shortTime_forceMap S hbb hT₁ hK bg (continuous_torusLift_slab hbg.continuousOn) hKbg
  obtain ⟨U, f, g, hFix⟩ := exists_shortTime_weightedFlatJet_pair hT hT₁ hb hp N hM hD hN hLip
  let JC (t : ℝ) := roughFlatJetDuhamel U.2.1.le b f t
  let JR (t : ℝ) := roughFlatJetDuhamel U.2.1.le b g t
  have hForce (t : ℝ) (ht : t ∈ Ioc 0 (U : ℝ)) (x : Torus2) :
      (roughHeatUnweight U.2.1.le b f t x, roughHeatUnweight U.2.1.le b g t x) =
        shortTimePoly S (shortTimeScaleData 1 1 (B t) (curvature S (B t)) ((L + Lreg) t) x)
          ((JC t).1.1 x, (JC t).1.2 x) ((JR t).1.1 x, (JR t).1.2 x) := by
    let u : Icc 0 (U : ℝ) := ⟨t, Ioc_subset_Icc_self ht⟩
    let v : Icc 0 T := ⟨t, ht.1.le, ht.2.trans U.2.2⟩
    let z := (roughJetWeight 0 t (JC t), roughJetWeight p t (JR t))
    have hNz : (f u, g u) = N (v, z) := (hFix u).2
    have hz : ‖z‖ ≤ 1 := (hFix u).1
    have hv := hNForce v z ht.1 hz x
    rw [← hNz] at hv
    have hq : t ^ (p + 1 / 2) = t ^ p * t ^ (1 / 2 : ℝ) := Real.rpow_add ht.1 _ _
    have hβt : t ^ (1 / 2 : ℝ) * t ^ p * t ^ p = t ^ β := by
      rw [← Real.rpow_add ht.1, ← Real.rpow_add ht.1]
      congr 1
      dsimp only [p, β]
      ring
    have hScale := shortTimePoly_scale S (Real.rpow_pos_of_pos ht.1 p).ne' (s := t ^ (1 / 2 : ℝ))
      (B t) ((L + Lreg) t) x ((JC t).1.1 x, (JC t).1.2 x) ((JR t).1.1 x, (JR t).1.2 x)
    have hzForce : shortTimePoly S (bg t x) (z.1.1 x, z.1.2 x) (z.2.1 x, z.2.2 x) =
        t ^ β • shortTimePoly S (shortTimeScaleData 1 1 (B t) (curvature S (B t))
          ((L + Lreg) t) x) ((JC t).1.1 x, (JC t).1.2 x) ((JR t).1.1 x, (JR t).1.2 x) := by
      simpa only [bg, z, roughJetWeight, ContinuousMap.smul_apply, Real.rpow_zero, one_smul,
        zero_add, hq, hβt] using hScale
    calc
      _ = t ^ (-b) • (f u x, g u x) := by
        simp only [roughHeatUnweight, IccExtend_of_mem U.2.1.le _ (Ioc_subset_Icc_self ht),
          ContinuousMap.smul_apply, Prod.smul_mk]
        rfl
      _ = _ := by rw [hv, hzForce, smul_smul, smul_smul, ← Real.rpow_add ht.1,
        ← Real.rpow_add ht.1, show -b + (b - β) + β = 0 by ring, Real.rpow_zero, one_smul]
  have hsub : Ioc 0 (U : ℝ) ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
    prod_mono (Ioc_subset_Ioc_right U.2.2) Subset.rfl
  obtain ⟨hC, hR⟩ := shortTime_classical_pair S U.2.1 (U.2.2.trans hT₁) hb
    (hBs.mono hsub) (hLs.mono hsub) f g hForce
  exact ⟨b, ⟨hbb, hb⟩, U, f, g, hC, hR, fun t ht => (hFix ⟨t, Ioc_subset_Icc_self ht⟩).1⟩

end System

end YangMillsGlobal.Proofs

end
