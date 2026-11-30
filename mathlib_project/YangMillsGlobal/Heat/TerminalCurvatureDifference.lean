/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.CurvNorm.GronwallFactor
public import YangMillsGlobal.Frozen.Heat.CovLapCurv
public import YangMillsGlobal.Frozen.Heat.CovLapOneForm
public import YangMillsGlobal.Frozen.Heat.IsClassicalSolOn
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Heat.TerminalForcedEnergy

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import YangMillsGlobal.Heat.CurvatureKernelBounds
import YangMillsGlobal.Heat.CurvatureKernelWordEvolution
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvaturePotentialWordLeibniz
import YangMillsGlobal.Heat.HigherBackwardKernelWords
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.ScalarTerminalCurvatureControl
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantLateHessian
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup

/-! # Terminal curvature difference

The ordered terminal derivatives of the difference between the curvature-coupled
and componentwise heat evolutions. See `Yang-Mills_Global.tex` L4350–4359 and L4492–4599.
-/

public section

namespace YangMillsGlobal.Proofs

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Topology
open scoped Interval

variable {n : ℕ} {𝔤 E V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private noncomputable abbrev differenceLift {W : Type*} (u : ℝ → Torus2 → W)
    (z : ℝ × (Fin 2 → ℝ)) :=
  u z.1 (torusProj z.2)

private theorem difference_potential_smooth
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {a b : ℝ} (hab : a < b)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → OneFormVal E}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (differenceLift B) (Icc a b ×ˢ univ))
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (differenceLift u) (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (differenceLift (fun r y => curvatureHeatPotential S act (B r) y (u r y)))
      (Icc a b ×ˢ univ) := by
  let F (z : ℝ × (Fin 2 → ℝ)) : Fin 2 → Fin 2 → 𝔤 := curvature S (B z.1) (torusProj z.2)
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) F (Icc a b ×ˢ univ) := by
    refine contDiffOn_pi.2 (fun i => contDiffOn_pi.2 (fun j => ?_))
    exact contDiffOn_curvature_torusLift S hab (m := (⊤ : ℕ∞)) (by simpa using hB) i j
  have hP := ((curvatureHeatAction act).contDiff.comp_contDiffOn hF).clm_apply hu
  simpa only [differenceLift, curvatureHeatPotential, smul_apply, Function.comp_apply, F]
    using hP.const_smul (2 : ℝ)

private theorem difference_classical (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {a b : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} {p q : ℝ → Torus2 → OneFormVal E}
    (hB : IsYMFlowOn S (Icc a b) B)
    (hp : IsClassicalSolOn (fun r => covLapOneForm act (B r)) (Icc a b) p)
    (hq : IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc a b) q) :
    IsClassicalSolOn (fun r f y => covLap (oneFormAct act) (B r) f y +
      curvatureHeatPotential S act (B r) y (q r y)) (Icc a b) (fun r y => q r y - p r y) := by
  refine ⟨hq.1.sub hp.1, fun r hr y => ?_⟩
  have hr' : r ∈ Icc a b := interior_subset hr
  have hA := contDiff_torusLift_slice (f := B) hB.1 hr'
  have hp' := contDiff_torusLift_slice (f := p) hp.1 hr'
  have hq' := contDiff_torusLift_slice (f := q) hq.1 hr'
  have hA₁ : ContDiff ℝ 1 (B r ∘ torusProj) := hA.of_le (by simp)
  have hp₂ : ContDiff ℝ 2 (p r ∘ torusProj) := hp'.of_le (by simp)
  have hq₂ : ContDiff ℝ 2 (q r ∘ torusProj) := hq'.of_le (by simp)
  have hsub : covLap (oneFormAct act) (B r) (fun z => q r z - p r z) y =
      covLap (oneFormAct act) (B r) (q r) y - covLap (oneFormAct act) (B r) (p r) y :=
    congrFun (covLap_sub_of_contDiff (oneFormAct act) hA₁ hq₂ hp₂) y
  apply ((hq.2 r hr y).sub (hp.2 r hr y)).congr_deriv
  dsimp only
  rw [covLapCurv_eq_covLap_oneFormAct_add_curvatureHeatPotential S act hA₁ hq₂,
    ← covLap_oneFormAct_eq_covLapOneForm act hA₁ hp₂, hsub]
  abel

private theorem difference_word_equation
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔤} {u G : ℝ → Torus2 → E}
    (hB : IsYMFlowOn S (Icc a b) B)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) (differenceLift G) (Icc a b ×ˢ univ))
    (hu : IsClassicalSolOn (fun r f y => covLap act (B r) f y + G r y) (Icc a b) u)
    (w : List (Fin 2)) :
    let R := fun r y => scalarHeatWordForcing S act (B r) (u r) w y +
      covariantDerivativeWord act (B r) (G r) w y
    ContinuousOn (differenceLift R) (Icc a b ×ˢ univ) ∧
      IsClassicalSolOn (fun r f y => covLap act (B r) f y + R r y) (Icc a b)
        (fun r => covariantDerivativeWord act (B r) (u r) w) := by
  intro R
  refine ⟨?_, ⟨contDiffOn_covariantDerivativeWord act hab hB.1 hu.1 w, fun r hr y => ?_⟩⟩
  · have hGw := (contDiffOn_covariantDerivativeWord act hab hB.1 hG w).continuousOn
    have hW : ContinuousOn (differenceLift (fun r => scalarHeatWordForcing S act (B r) (u r) w))
        (Icc a b ×ˢ univ) := by
      cases w with
      | nil =>
        change ContinuousOn (fun _ => (0 : E)) _
        exact continuousOn_const
      | cons i w =>
        exact (isClassicalSolOn_covariantDerivativeWord_divergence_internal
          S act hact hab hB hG hu i w).1
    exact hW.add hGw
  · rw [interior_Icc] at hr
    exact hasDerivAt_covariantDerivativeWord_forced_Icc_internal S act hact hB hG hu hr w y

private theorem difference_row_continuous {a c : ℝ} {f : ℝ → Torus2 → ℝ}
    (hf : Continuous (fun z : Icc a c × Torus2 => f z.1 z.2)) :
    ContinuousOn (fun r => ∫ y, f r y) (Icc a c) := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun r : Icc a c => ∫ y, f r y)
  simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
    (μ := (volume : Measure Torus2)) (s := univ) (f := fun (r : Icc a c) y => f r y)
    hf isCompact_univ

private theorem difference_primitive_deriv {a c : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a c)) {r : ℝ} (hr : r ∈ Ioo a c) :
    HasDerivAt (fun t => ∫ v in a..t, f v) (f r) r := by
  let F : C(Icc a c, ℝ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hf⟩
  let g := IccExtend (hr.1.trans hr.2).le F
  have hgc : Continuous g := F.continuous.Icc_extend'
  have hg (v : ℝ) (hv : v ∈ Icc a c) : g v = f v := by
    rw [show g = IccExtend (hr.1.trans hr.2).le F from rfl, IccExtend_of_mem _ _ hv]
    rfl
  have h := intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable a r)
    hgc.aestronglyMeasurable.stronglyMeasurableAtFilter hgc.continuousAt
  rw [hg r (Ioo_subset_Icc_self hr)] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le ht.1.le] at hv
  exact (hg v ⟨hv.1, hv.2.trans ht.2.le⟩).symm

private theorem difference_primitive_continuous {a c : ℝ} (hac : a ≤ c) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a c)) :
    ContinuousOn (fun t => ∫ r in a..t, f r) (Icc a c) := by
  have hI : IntegrableOn f (uIcc a c) volume := by
    rw [uIcc_of_le hac]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hac).mp
      (hf.intervalIntegrable_of_Icc hac)
  simpa only [uIcc_of_le hac] using intervalIntegral.continuousOn_primitive_interval hI

private theorem difference_row_deriv
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a c b : ℝ} (hac : a < c) (hcb : c < b) (x : Torus2)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u G : ℝ → Torus2 → E}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (differenceLift B) (Icc a c ×ˢ univ))
    (hG : ContinuousOn (differenceLift G) (Icc a c ×ˢ univ))
    (hu : IsClassicalSolOn (fun r f y => covLap act (B r) f y + G r y) (Icc a c) u)
    {r : ℝ} (hr : r ∈ Ioo a c) :
    let K := fun t y => torusHeatKernel (b - t) (x - y)
    HasDerivAt (fun t => ∫ y, K t y * ‖u t y‖ ^ 2)
      (2 * ((∫ y, K r y * inner ℝ (u r y) (G r y)) -
        ∫ y, K r y * ∑ j : Fin 2, ‖covD act (B r) j (u r) y‖ ^ 2)) r := by
  intro K
  let e (t : ℝ) := ∫ y, K t y * ‖u t y‖ ^ 2
  let f (t : ℝ) := ∫ y, K t y * inner ℝ (u t y) (G t y)
  let d (t : ℝ) := ∫ y, K t y * ∑ j : Fin 2, ‖covD act (B t) j (u t) y‖ ^ 2
  have hK := lateHeatRow_backwardWeight (a := a) hcb x
  have hKc := continuous_torusLift_slab (f := K) hK.1.continuousOn
  have hUc := continuous_torusLift_slab (f := u) hu.1.continuousOn
  have hGc := continuous_torusLift_slab (f := G) hG
  have hc (j : Fin 2) :=
    continuous_torusLift_slab (f := fun t => covD act (B t) j (u t))
      (contDiffOn_covD_torusLift act hac (m := (⊤ : ℕ∞)) hB
        (by simpa using hu.1) j).continuousOn
  have hfc : ContinuousOn f (Icc a c) := difference_row_continuous (hKc.mul (hUc.inner hGc))
  have hdc : ContinuousOn d (Icc a c) := difference_row_continuous
    (hKc.mul (continuous_finsetSum _ fun j _ => (hc j).norm.pow 2))
  have hEq (t : ℝ) (ht : t ∈ Ioo a c) :
      e t = e a + 2 * ∫ v in a..t, f v - d v := by
    have hsub : Icc a t ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Icc a c ×ˢ univ :=
      prod_mono (Icc_subset_Icc_right ht.2.le) subset_rfl
    have hut : IsClassicalSolOn
        (fun s g y => covLap act (B s) g y + G s y +
          ∑ j : Fin 2, covD act (B s) j (fun _ => 0) y) (Icc a t) u := by
      refine ⟨hu.1.mono hsub, fun s hs y => ?_⟩
      rw [interior_Icc] at hs
      have hs' : s ∈ interior (Icc a c) := by
        rw [interior_Icc]
        exact ⟨hs.1, hs.2.trans ht.2⟩
      simpa [covD, torusPartial] using hu.2 s hs' y
    have h := weightedBackwardCaloric_divergence_energy_identity act hskew
      (a := a - 1) (l := a) (c := t) (α := 0) (by linarith) ht.1
      ((hB.of_le (by simp)).mono hsub) (hG.mono hsub) (fun _ => contDiffOn_const)
      (hK.1.mono hsub) (fun s hs y => hK.2.1 s ⟨hs.1, hs.2.trans ht.2⟩ y) hut
    have h' : (1 / 2 : ℝ) * e t + (∫ v in a..t, d v) =
        (1 / 2 : ℝ) * e a + ∫ v in a..t, f v := by
      simpa [K, e, f, d, Real.rpow_zero, real_inner_comm] using h
    rw [intervalIntegral.integral_sub
      ((hfc.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
      ((hdc.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)]
    linarith only [h']
  change HasDerivAt e (2 * (f r - d r)) r
  refine ((difference_primitive_deriv (hfc.sub hdc) hr).const_mul 2 |>.const_add (e a))
    |>.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht using hEq t ht

private theorem difference_integrating_factor {a c : ℝ} (hac : a < c)
    {e d α : ℝ → ℝ}
    (he : ContinuousOn e (Icc a c)) (hd : ContinuousOn d (Icc a c))
    (hα : ContinuousOn α (Icc a c))
    (hd₀ : ∀ r ∈ Icc a c, 0 ≤ d r) (hα₀ : ∀ r ∈ Icc a c, 0 ≤ α r)
    (hbal : ∀ r ∈ Ioo a c, ∃ e', HasDerivAt e e' r ∧ e' + d r ≤ α r * e r) :
    e c + (∫ r in a..c, d r) ≤ Real.exp (∫ r in a..c, α r) * e a := by
  let A (r : ℝ) := ∫ t in a..r, α t
  let F (r : ℝ) := e r + ∫ t in a..r, d t
  let W (r : ℝ) := Real.exp (-A r) * F r
  have hWc : ContinuousOn W (Icc a c) :=
    (Real.continuous_exp.comp_continuousOn (difference_primitive_continuous hac.le hα).neg).mul
      (he.add (difference_primitive_continuous hac.le hd))
  have hder (r : ℝ) (hr : r ∈ Ioo a c) :
      ∃ w, HasDerivAt W w r ∧ w ≤ 0 := by
    obtain ⟨e', he', hle⟩ := hbal r hr
    have hr' := Ioo_subset_Icc_self hr
    have hD : 0 ≤ ∫ t in a..r, d t := intervalIntegral.integral_nonneg hr.1.le
      fun t ht => hd₀ t (Icc_subset_Icc_right hr.2.le ht)
    refine ⟨_, (difference_primitive_deriv hα hr).neg.exp.mul
      (he'.add (difference_primitive_deriv hd hr)), ?_⟩
    have hF : e' + d r - α r * F r ≤ 0 := by
      dsimp only [F]
      nlinarith only [hle, mul_nonneg (hα₀ r hr') hD]
    calc
      _ = Real.exp (-A r) * (e' + d r - α r * F r) := by simp only [A, Pi.neg_apply]; ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) hF
  have hanti : AntitoneOn W (Icc a c) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a c) hWc
    · intro r hr
      rw [interior_Icc] at hr
      exact (hder r hr).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      obtain ⟨w, hw, hw₀⟩ := hder r hr
      rwa [hw.deriv]
  have h := hanti (left_mem_Icc.mpr hac.le) (right_mem_Icc.mpr hac.le) hac.le
  have h₀ : W a = e a := by simp [W, A, F]
  rw [h₀] at h
  change Real.exp (-A c) * F c ≤ e a at h
  rw [Real.exp_neg, ← div_eq_inv_mul] at h
  exact (div_le_iff₀ (Real.exp_pos _)).mp h |>.trans_eq (mul_comm _ _)

private theorem difference_integral_list {ι : Type*} (L : List ι) (f : ι → Torus2 → ℝ)
    (hf : ∀ w ∈ L, Continuous (f w)) :
    (∫ y, (L.map fun w => f w y).sum) = (L.map fun w => ∫ y, f w y).sum := by
  induction L with
  | nil => simp
  | cons w L ih =>
    have hL v hv := hf v (List.mem_cons_of_mem w hv)
    simp only [List.map_cons, List.sum_cons]
    rw [integral_add ((hf w List.mem_cons_self).integrable_of_hasCompactSupport
      (.of_compactSpace _)) ((backwardWord_continuous_list L hL).integrable_of_hasCompactSupport
      (.of_compactSpace _)), ih hL]

private theorem difference_deriv_list {ι : Type*} (L : List ι) (u : ι → ℝ → ℝ)
    (d : ι → ℝ) (r : ℝ) (h : ∀ w ∈ L, HasDerivAt (u w) (d w) r) :
    HasDerivAt (fun t => (L.map fun w => u w t).sum) (L.map d).sum r := by
  induction L with
  | nil => exact hasDerivAt_const r 0
  | cons w L ih =>
    exact (h w List.mem_cons_self).add (ih fun v hv => h v (List.mem_cons_of_mem w hv))

private theorem difference_word_dissipation {W : Type*} [AddCommMonoid W]
    (L : List (List (Fin 2))) (f : List (Fin 2) → W) :
    ((L.flatMap fun w => [0 :: w, 1 :: w]).map f).sum =
      (L.map fun w => ∑ i : Fin 2, f (i :: w)).sum := by
  induction L with
  | nil => rfl
  | cons w L ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, add_zero, ih, Fin.sum_univ_two]

private theorem difference_word_count (j : ℕ) : (covariantDerivativeWords j).length = 2 ^ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [covariantDerivativeWords, List.length_flatMap]
    simp [ih, pow_succ, Nat.mul_comm]

private theorem difference_word_row_deriv
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a c b : ℝ} (hac : a < c) (hcb : c < b) (x : Torus2)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → E}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (differenceLift B) (Icc a c ×ˢ univ))
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (differenceLift u) (Icc a c ×ˢ univ))
    (G : List (Fin 2) → ℝ → Torus2 → E) (j : ℕ)
    (hG : ∀ w ∈ covariantDerivativeWords j,
      ContinuousOn (differenceLift (G w)) (Icc a c ×ˢ univ))
    (hs : ∀ w ∈ covariantDerivativeWords j,
      IsClassicalSolOn (fun r f y => covLap act (B r) f y + G w r y) (Icc a c)
        (fun r => covariantDerivativeWord act (B r) (u r) w))
    {r : ℝ} (hr : r ∈ Ioo a c) :
    let K := fun t y => torusHeatKernel (b - t) (x - y)
    let Q := fun j r => covariantWordEnergy act (B r) (u r) j
    let W := fun y => ((covariantDerivativeWords j).map fun w =>
      inner ℝ (covariantDerivativeWord act (B r) (u r) w y) (G w r y)).sum
    HasDerivAt (fun t => ∫ y, K t y * Q j t y)
      (2 * ∫ y, K r y * (W y - Q (j + 1) r y)) r := by
  intro K Q W
  let L := covariantDerivativeWords j
  let U (w : List (Fin 2)) (t : ℝ) := covariantDerivativeWord act (B t) (u t) w
  let e (w : List (Fin 2)) (t : ℝ) (y : Torus2) := K t y * ‖U w t y‖ ^ 2
  let f (w : List (Fin 2)) (y : Torus2) := K r y * inner ℝ (U w r y) (G w r y)
  let d (w : List (Fin 2)) (y : Torus2) := K r y * ∑ i : Fin 2, ‖U (i :: w) r y‖ ^ 2
  have hK (t : ℝ) (ht : t ∈ Icc a c) : Continuous (K t) :=
    continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice (f := K) (lateHeatRow_backwardWeight hcb x).1 ht).continuous
  have hU (w : List (Fin 2)) (t : ℝ) (ht : t ∈ Icc a c) : Continuous (U w t) :=
    continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice (f := U w) (contDiffOn_covariantDerivativeWord act hac hB hu w)
        ht).continuous
  have hf (w : List (Fin 2)) (hw : w ∈ L) : Continuous (f w) := by
    refine (hK r (Ioo_subset_Icc_self hr)).mul
      ((hU w r (Ioo_subset_Icc_self hr)).inner ?_)
    exact (continuous_torusLift_slab (f := G w) (hG w hw)).comp
      (continuous_const (y := (⟨r, Ioo_subset_Icc_self hr⟩ : Icc a c)) |>.prodMk continuous_id)
  have hd (w : List (Fin 2)) : Continuous (d w) :=
    (hK r (Ioo_subset_Icc_self hr)).mul
      (continuous_finsetSum _ fun i _ => (hU (i :: w) r (Ioo_subset_Icc_self hr)).norm.pow 2)
  have hpoint (y : Torus2) : K r y * (W y - Q (j + 1) r y) =
      (L.map fun w => f w y - d w y).sum := by
    simp only [W, Q, covariantWordEnergy, covariantDerivativeWords, difference_word_dissipation,
      f, d, L, U]
    generalize covariantDerivativeWords j = M
    induction M with
    | nil => simp
    | cons v M ih =>
      simp only [List.map_cons, List.sum_cons] at *
      linear_combination ih
  have hDeriv := difference_deriv_list L (fun w t => ∫ y, e w t y)
    (fun w => 2 * ((∫ y, f w y) - ∫ y, d w y)) r
    (fun w hw => difference_row_deriv act hskew hac hcb x hB (hG w hw) (hs w hw) hr)
  have he (t : ℝ) (ht : t ∈ Icc a c) :
      (∫ y, K t y * Q j t y) = (L.map fun w => ∫ y, e w t y).sum := by
    simp only [Q, covariantWordEnergy, ← List.sum_map_mul_left, L, e, U]
    exact difference_integral_list L (fun w y => e w t y)
      (fun w _ => (hK t ht).mul ((hU w t ht).norm.pow 2))
  have hrate : 2 * (∫ y, K r y * (W y - Q (j + 1) r y)) =
      (L.map fun w => 2 * ((∫ y, f w y) - ∫ y, d w y)).sum := by
    simp_rw [hpoint]
    rw [difference_integral_list L (fun w y => f w y - d w y) (fun w hw => (hf w hw).sub (hd w)),
      ← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro w hw
    rw [integral_sub ((hf w hw).integrable_of_hasCompactSupport (.of_compactSpace _))
      ((hd w).integrable_of_hasCompactSupport (.of_compactSpace _))]
  rw [hrate]
  exact hDeriv.congr_of_eventuallyEq
    (eventuallyEq_of_mem (Icc_mem_nhds hr.1 hr.2) he)

private theorem difference_weighted_work
    {z ρ χ M c₀ c₁ c₂ e₀ e₁ e₂ w₀ w₁ w₂ : ℝ}
    (hz : 0 ≤ z) (hρ' : ρ ≤ 1 / 4) (hχ : χ = 0 ∨ χ = 1)
    (hM : 0 ≤ M) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (he₀ : 0 ≤ e₀) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (hw₀ : 2 * w₀ ≤ M * (c₀ * e₀))
    (hw₁ : 2 * w₁ ≤ M * (c₀ * e₁ + c₁ * (Real.sqrt e₁ * Real.sqrt e₀)))
    (hw₂ : 2 * w₂ ≤ M * (c₀ * e₂ + c₁ * (Real.sqrt e₂ * Real.sqrt e₁) +
      c₂ * (Real.sqrt e₂ * Real.sqrt e₀))) :
    let P := e₀ + z ^ 2 * e₁ + χ * z ^ 4 * e₂
    let R := M * c₀ + M ^ 2 * z ^ 2 * c₀ ^ 2 + 2 * M * z * c₁ + M * χ * z ^ 2 * c₂
    2 * w₀ + z ^ 2 * (2 * w₁) + χ * z ^ 4 * (2 * w₂) +
      ρ * e₁ + 2 * ρ * χ * z ^ 2 * e₂ ≤ e₁ + z ^ 2 * e₂ + R * P := by
  intro P R
  have hχ₀ : 0 ≤ χ := by rcases hχ with rfl | rfl <;> norm_num
  have hχ₁ : χ ≤ 1 := by rcases hχ with rfl | rfl <;> norm_num
  have hχ₂ : χ ^ 2 = χ := by rcases hχ with rfl | rfl <;> norm_num
  let x₀ := Real.sqrt e₀
  let x₁ := z * Real.sqrt e₁
  let x₂ := χ * z ^ 2 * Real.sqrt e₂
  have hx₀ : x₀ ^ 2 = e₀ := Real.sq_sqrt he₀
  have hx₁ : x₁ ^ 2 = z ^ 2 * e₁ := by dsimp only [x₁]; rw [mul_pow, Real.sq_sqrt he₁]
  have hx₂ : x₂ ^ 2 = χ * z ^ 4 * e₂ := by
    dsimp only [x₂]
    rw [mul_pow, mul_pow, hχ₂, Real.sq_sqrt he₂]
    ring
  have hP : P = x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 := by rw [hx₀, hx₁, hx₂]
  have h10 : x₁ * x₀ ≤ P := by
    rw [hP]
    nlinarith only [sq_nonneg (x₁ - x₀), sq_nonneg x₀, sq_nonneg x₁, sq_nonneg x₂]
  have h21 : x₂ * x₁ ≤ P := by
    rw [hP]
    nlinarith only [sq_nonneg (x₂ - x₁), sq_nonneg x₀, sq_nonneg x₁, sq_nonneg x₂]
  have h20 : x₂ * x₀ ≤ P := by
    rw [hP]
    nlinarith only [sq_nonneg (x₂ - x₀), sq_nonneg x₀, sq_nonneg x₁, sq_nonneg x₂]
  have h20' : x₂ * x₀ ≤ χ * P := by
    rcases hχ with rfl | rfl
    · simp [x₂]
    · simpa only [one_mul] using h20
  have hs₁ : M * c₀ * (z ^ 2 * e₁) ≤
      e₁ / 2 + (M ^ 2 * z ^ 2 * c₀ ^ 2) * (z ^ 2 * e₁) / 2 := by
    nlinarith only [mul_nonneg (sq_nonneg (M * c₀ * z ^ 2 - 1)) he₁]
  have hs₂ : M * c₀ * (χ * z ^ 4 * e₂) ≤
      (z ^ 2 * e₂) / 2 + (M ^ 2 * z ^ 2 * c₀ ^ 2) * (χ * z ^ 4 * e₂) / 2 := by
    have h := mul_nonneg (sq_nonneg (M * c₀ * z ^ 2 - 1))
      (mul_nonneg (mul_nonneg hχ₀ (sq_nonneg z)) he₂)
    have h' := mul_nonneg (sub_nonneg.mpr hχ₁) (mul_nonneg (sq_nonneg z) he₂)
    nlinarith only [h, h']
  have hd₁ : ρ * e₁ ≤ e₁ / 2 := by nlinarith only [mul_le_mul_of_nonneg_right hρ' he₁, he₁]
  have hd₂ : 2 * ρ * χ * z ^ 2 * e₂ ≤ z ^ 2 * e₂ / 2 := by
    have h := mul_le_mul_of_nonneg_right hρ' (mul_nonneg (mul_nonneg hχ₀ (sq_nonneg z)) he₂)
    have h' := mul_le_mul_of_nonneg_right hχ₁ (mul_nonneg (sq_nonneg z) he₂)
    nlinarith only [h, h']
  have h0 := mul_le_mul_of_nonneg_left (show e₀ ≤ P by
    dsimp only [P]
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ z ^ 2 * e₁)).trans
      (le_add_of_nonneg_right (by positivity)))
    (mul_nonneg hM hc₀)
  have h01 := mul_le_mul_of_nonneg_left h10 (by positivity : 0 ≤ M * z * c₁)
  have h12 := mul_le_mul_of_nonneg_left h21 (by positivity : 0 ≤ M * z * c₁)
  have h02 := mul_le_mul_of_nonneg_left h20' (by positivity : 0 ≤ M * z ^ 2 * c₂)
  have hw₁' := mul_le_mul_of_nonneg_left hw₁ (sq_nonneg z)
  have hw₂' := mul_le_mul_of_nonneg_left hw₂ (mul_nonneg hχ₀ (pow_nonneg hz 4))
  have hs : (M ^ 2 * z ^ 2 * c₀ ^ 2) * (z ^ 2 * e₁ + χ * z ^ 4 * e₂) / 2 ≤
      (M ^ 2 * z ^ 2 * c₀ ^ 2) * P := by
    have h' : (z ^ 2 * e₁ + χ * z ^ 4 * e₂) / 2 ≤ P := by
      dsimp only [P]
      linarith only [he₀, mul_nonneg (sq_nonneg z) he₁,
        mul_nonneg (mul_nonneg hχ₀ (pow_nonneg hz 4)) he₂]
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left h'
      (by positivity : 0 ≤ M ^ 2 * z ^ 2 * c₀ ^ 2)
  dsimp only [R, x₀, x₁, x₂] at *
  nlinarith only [hs, hw₀, hw₁', hw₂', hs₁, hs₂, hd₁, hd₂, h0, h01, h12, h02]

private theorem difference_ofReal_list {ι : Type*} (L : List ι) (f : ι → ℝ)
    (hf : ∀ i ∈ L, 0 ≤ f i) :
    ENNReal.ofReal (L.map f).sum = (L.map fun i => ENNReal.ofReal (f i)).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    have hL j hj := hf j (List.mem_cons_of_mem i hj)
    have hs : 0 ≤ (L.map f).sum := by
      apply List.sum_nonneg
      intro v hv
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      exact hL j hj
    simp only [List.map_cons, List.sum_cons, ENNReal.ofReal_add (hf i List.mem_cons_self) hs, ih hL]

/-- Internal. Bound curvature words by a continuous time profile with controlled integrals. -/
theorem difference_curvature_profile
    (S : YMHSetting n 𝔤 V) {a b : ℝ} (hab : a < b)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc a b ×ˢ univ)) (k : ℕ) :
    let F := fun r => curvature S (B r)
    let A := curvNorm S B F a b k
    A ≠ ⊤ ∧ ∃ c : ℕ → ℝ → ℝ,
      (∀ i, Continuous (c i)) ∧ (∀ i r, 0 ≤ c i r) ∧
      (∀ i r, r ∈ Icc a b → ∀ y,
        ((covariantDerivativeWords i).map fun w =>
          twoFormNorm (twoFormDerivativeWord S B F w r y)).sum ≤ c i r) ∧
      ENNReal.ofReal (∫ r in a..b, c 0 r) = twoFormL1LinfNorm F a b ∧
      (∀ i ≤ k, (∫ r in a..b, Real.sqrt (r - a) ^ i * c i r) ≤ A.toReal) ∧
      Real.sqrt (∫ r in a..b, (r - a) * c 0 r ^ 2) ≤ A.toReal := by
  intro F A
  let f (w : List (Fin 2)) (r : ℝ) :=
    covariantDerivativeWord S.bracket (B r) (fun y => F r y 0 1) w
  let U (w : List (Fin 2)) : C(Icc a b × Torus2, 𝔤) := ⟨_, continuous_torusLift_slab
    (f := f w) (contDiffOn_covariantDerivativeWord S.bracket hab hB
      (u := fun r y => F r y 0 1)
      (contDiffOn_curvature_torusLift S hab (m := (⊤ : ℕ∞)) (by simpa using hB)
        0 1) w).continuousOn⟩
  let u (w : List (Fin 2)) (r : ℝ) := ‖(U w).curry (projIcc a b hab.le r)‖
  let c (i : ℕ) (r : ℝ) := ((covariantDerivativeWords i).map fun w => u w r).sum
  have huc (w : List (Fin 2)) : Continuous (u w) :=
    ((U w).curry.continuous.comp continuous_projIcc).norm
  have hc (i : ℕ) : Continuous (c i) :=
    backwardWord_continuous_list _ (fun w _ => huc w)
  have hcn (i : ℕ) (r : ℝ) : 0 ≤ c i r :=
    List.sum_nonneg <| by
      intro v hv
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
      exact norm_nonneg _
  have hpoint (w : List (Fin 2)) (r : ℝ) (hr : r ∈ Icc a b) (y : Torus2) :
      twoFormNorm (twoFormDerivativeWord S B F w r y) ≤ u w r := by
    rw [twoFormNorm_twoFormDerivativeWord_curvature]
    dsimp only [u]
    rw [projIcc_of_mem hab.le hr]
    exact ContinuousMap.norm_coe_le_norm ((U w).curry ⟨r, hr⟩) y
  let Z (w : List (Fin 2)) (s r : ℝ) := (r - a) ^ s * u w r
  have hZ (w : List (Fin 2)) {s : ℝ} (hs : 0 ≤ s) : ContinuousOn (Z w s) (Icc a b) :=
    ((continuousOn_id.sub continuousOn_const).rpow_const (fun _ _ => Or.inr hs)).mul
      (huc w).continuousOn
  have hZn (w : List (Fin 2)) (s : ℝ) (r : ℝ) (hr : r ∈ Icc a b) : 0 ≤ Z w s r :=
    mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hr.1) _) (norm_nonneg _)
  have hform (w : List (Fin 2)) (s r : ℝ) (hr : r ∈ Icc a b) :
      weightedTwoFormSup S B F w s a r = ENNReal.ofReal (Z w s r) := by
    have hsup : (⨆ y, ENNReal.ofReal (twoFormNorm (twoFormDerivativeWord S B F w r y))) =
        ENNReal.ofReal (u w r) := by
      apply le_antisymm
      · exact iSup_le fun y => ENNReal.ofReal_le_ofReal (hpoint w r hr y)
      · rw [show u w r = ⨆ y, ‖f w r y‖ by
            dsimp only [u]
            rw [projIcc_of_mem hab.le hr, ContinuousMap.norm_eq_iSup_norm]; rfl]
        simpa only [twoFormNorm_twoFormDerivativeWord_curvature, f, F] using
          ofReal_iSup_le_iSup_ofReal (fun y => ‖f w r y‖)
    rw [weightedTwoFormSup, hsup, ← ENNReal.ofReal_mul (Real.rpow_nonneg (sub_nonneg.mpr hr.1) _)]
  have hL (w : List (Fin 2)) {s : ℝ} (hs : 0 ≤ s) :
      (∫⁻ r in Icc a b, weightedTwoFormSup S B F w s a r) =
        ENNReal.ofReal (∫ r in a..b, Z w s r) := by
    rw [intervalIntegral.integral_of_le hab.le,
      ofReal_integral_eq_lintegral_ofReal ((hZ w hs).intervalIntegrable_of_Icc hab.le).1
        (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr =>
          hZn w s r (Ioc_subset_Icc_self hr)),
      restrict_Ioc_eq_restrict_Icc]
    exact setLIntegral_congr_fun measurableSet_Icc (hform w s)
  have hL₂ (w : List (Fin 2)) {s : ℝ} (hs : 0 ≤ s) :
      (∫⁻ r in Icc a b, weightedTwoFormSup S B F w s a r ^ (2 : ℝ)) =
        ENNReal.ofReal (∫ r in a..b, Z w s r ^ 2) := by
    have hC : ContinuousOn (fun r => Z w s r ^ 2) (Icc a b) := (hZ w hs).pow 2
    rw [intervalIntegral.integral_of_le hab.le,
      ofReal_integral_eq_lintegral_ofReal (f := fun r => Z w s r ^ 2)
        (hC.intervalIntegrable_of_Icc hab.le).1
        (ae_of_all _ fun r => sq_nonneg (Z w s r)), restrict_Ioc_eq_restrict_Icc]
    apply setLIntegral_congr_fun measurableSet_Icc
    intro r hr
    dsimp only
    rw [hform w s r hr, ENNReal.ofReal_rpow_of_nonneg (hZn w s r hr) (by norm_num : 0 ≤ (2 : ℝ)),
      Real.rpow_two]
  have hA : A ≠ ⊤ := by
    unfold A curvNorm
    apply ENNReal.sum_ne_top.mpr
    intro i _
    have hF (w : List (Fin 2)) :
        (∫⁻ r in Icc a b, weightedTwoFormSup S B F w (((i : ℝ) + 1) / 2) a r ^ (2 : ℝ)) ^
              (1 / 2 : ℝ) + (∫⁻ r in Icc a b, weightedTwoFormSup S B F w ((i : ℝ) / 2) a r) ≠
          ⊤ := by
      rw [hL₂ w (by positivity), hL w (by positivity), ENNReal.add_ne_top]
      exact ⟨ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top,
        ENNReal.ofReal_ne_top⟩
    generalize covariantDerivativeWords i = L
    induction L with
    | nil => simp
    | cons w L ih => exact ENNReal.add_ne_top.mpr ⟨hF w, ih⟩
  refine ⟨hA, c, hc, hcn, fun i r hr y => List.sum_le_sum fun w _ => hpoint w r hr y,
    ?_, ?_, ?_⟩
  · have heq : (fun r => c 0 r) = Z [] 0 := by
      funext r
      simp [c, Z, covariantDerivativeWords, Real.rpow_zero]
    rw [heq, ← hL [] le_rfl]
    simp only [weightedTwoFormSup, Real.rpow_zero, ENNReal.ofReal_one, one_mul, twoFormL1LinfNorm]
    rfl
  · intro i hi
    have hC (L : List (List (Fin 2))) :
        ContinuousOn (fun r => (L.map fun w => Z w ((i : ℝ) / 2) r).sum) (Icc a b) := by
      induction L with
      | nil => exact continuousOn_const
      | cons w L ih => exact (hZ w (by positivity)).add ih
    have hS : ∀ (L : List (List (Fin 2))),
        (∫ r in a..b, (L.map fun w => Z w ((i : ℝ) / 2) r).sum) =
          (L.map fun w => ∫ r in a..b, Z w ((i : ℝ) / 2) r).sum := by
      intro L
      induction L with
      | nil => simp
      | cons w L ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [intervalIntegral.integral_add ((hZ w (by positivity)).intervalIntegrable_of_Icc hab.le)
          ((hC L).intervalIntegrable_of_Icc hab.le),
          ih]
    have hEq : (∫ r in a..b, Real.sqrt (r - a) ^ i * c i r) =
        ((covariantDerivativeWords i).map fun w => ∫ r in a..b, Z w ((i : ℝ) / 2) r).sum := by
      rw [← hS]
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hab.le] at hr
      have hpow : Real.sqrt (r - a) ^ i = (r - a) ^ ((i : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (sub_nonneg.mpr hr.1)]
        ring_nf
      dsimp only
      rw [hpow]
      simp only [Z, c, List.sum_map_mul_left]
    apply (ENNReal.ofReal_le_iff_le_toReal hA).mp
    rw [hEq, difference_ofReal_list _ _ (fun w _ =>
      intervalIntegral.integral_nonneg hab.le (hZn w _) )]
    simp_rw [← hL _ (show 0 ≤ (i : ℝ) / 2 by positivity)]
    exact (List.sum_le_sum fun w _ => le_add_self).trans
      (Finset.single_le_sum (f := fun j => ((covariantDerivativeWords j).map fun w =>
        (∫⁻ r in Icc a b, weightedTwoFormSup S B F w (((j : ℝ) + 1) / 2) a r ^ (2 : ℝ)) ^
            (1 / 2 : ℝ) + ∫⁻ r in Icc a b, weightedTwoFormSup S B F w ((j : ℝ) / 2) a r).sum)
        (fun _ _ => zero_le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  · have hEq : (∫ r in a..b, (r - a) * c 0 r ^ 2) = ∫ r in a..b, Z [] (1 / 2) r ^ 2 := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hab.le] at hr
      simp only [Z, c, covariantDerivativeWords, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt (sub_nonneg.mpr hr.1)]
    apply (ENNReal.ofReal_le_iff_le_toReal hA).mp
    rw [hEq, Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg
      (intervalIntegral.integral_nonneg hab.le fun r _ => sq_nonneg (Z [] (1 / 2) r))
      (by norm_num : 0 ≤ (1 / 2 : ℝ)), ← hL₂ [] (show 0 ≤ (1 / 2 : ℝ) by norm_num)]
    have h := Finset.single_le_sum (f := fun j => ((covariantDerivativeWords j).map fun w =>
      (∫⁻ r in Icc a b, weightedTwoFormSup S B F w (((j : ℝ) + 1) / 2) a r ^ (2 : ℝ)) ^
          (1 / 2 : ℝ) + ∫⁻ r in Icc a b, weightedTwoFormSup S B F w ((j : ℝ) / 2) a r).sum)
      (fun _ _ => (zero_le : (0 : ℝ≥0∞) ≤ _)) (Finset.mem_range.mpr (Nat.zero_lt_succ k))
    simp only [covariantDerivativeWords, Nat.cast_zero, zero_add, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero] at h
    exact le_self_add.trans h

private theorem difference_word_add (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {A : Torus2 → OneFormVal 𝔤} {u v : Torus2 → E}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    (hu : ContDiff ℝ (⊤ : ℕ∞) (u ∘ torusProj))
    (hv : ContDiff ℝ (⊤ : ℕ∞) (v ∘ torusProj)) (w : List (Fin 2)) :
    covariantDerivativeWord act A (u + v) w =
      covariantDerivativeWord act A u w + covariantDerivativeWord act A v w := by
  have hS (f : Torus2 → E) (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj)) (w : List (Fin 2)) :
      ContDiff ℝ (⊤ : ℕ∞) (covariantDerivativeWord act A f w ∘ torusProj) := by
    induction w with
    | nil => exact hf
    | cons i w ih => exact contDiff_covD_comp_torusProj _ hA (by simpa using ih) i
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [covariantDerivativeWord, ih]
    exact funext (covD_add_of_differentiable act A
      ((hS u hu w).differentiable (by simp)) ((hS v hv w).differentiable (by simp)) i)

private noncomputable def differenceActionNorm (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) : ℝ :=
  ‖act.toContinuousBilinearMap‖

private theorem difference_action_norm_nonneg (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) :
    0 ≤ differenceActionNorm act := norm_nonneg act.toContinuousBilinearMap

/-- Internal. A common bound for the componentwise action and the curvature potential. -/
noncomputable def differenceActionBound (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) : ℝ :=
  512 * (1 + differenceActionNorm act + differenceActionNorm (oneFormAct act))

/-- Internal. The coupled action bound is nonnegative. -/
theorem differenceActionBound_nonneg (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) :
    0 ≤ differenceActionBound act := by
  unfold differenceActionBound
  have := difference_action_norm_nonneg act
  have := difference_action_norm_nonneg (oneFormAct act)
  positivity

private theorem difference_commutator_bound (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤) (u : Torus2 → E)
    (y : Torus2) {j : ℕ} (hj : j ≤ 2) (s : ℝ) (hs : 0 ≤ s) (Q c : ℕ → ℝ)
    (hc : ∀ i, 0 ≤ c i)
    (hrate : ∀ i, scalarWordCurvatureRate S act A i y ≤ 4 * differenceActionNorm act * c i)
    (hu : ∀ i, s * Real.sqrt (covariantWordEnergy act A u i y) ≤ Real.sqrt (Q i)) :
    s ^ 2 * covariantWordForcingWork S act A u j y ≤ 64 * differenceActionNorm act *
      ∑ i ∈ Finset.range (j + 1), c i * (Real.sqrt (Q j) * Real.sqrt (Q (j - i))) := by
  let M := ∑ i ∈ Finset.range (j + 1), c i * (Real.sqrt (Q j) * Real.sqrt (Q (j - i)))
  let N := differenceActionNorm act
  have hN : 0 ≤ N := difference_action_norm_nonneg act
  have hpow : (4 : ℝ) ^ j ≤ 16 := by
    exact (pow_le_pow_right₀ (by norm_num) hj).trans_eq (by norm_num)
  let X (i : ℕ) := Real.sqrt (covariantWordEnergy act A u i y)
  refine (mul_le_mul_of_nonneg_left (covariantWordForcingWork_le S act A u j y)
    (sq_nonneg _)).trans ?_
  change s ^ 2 * ((4 : ℝ) ^ j * ∑ i ∈ Finset.range j,
    scalarWordCurvatureRate S act A i y * X j * X (j - i)) ≤ _
  have hsum : s ^ 2 * (∑ i ∈ Finset.range j,
      scalarWordCurvatureRate S act A i y * X j * X (j - i)) ≤ 4 * N * M := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ Finset.range j, 4 * N *
          (c i * (Real.sqrt (Q j) * Real.sqrt (Q (j - i)))) := by
        apply Finset.sum_le_sum
        intro i _
        calc
          _ = scalarWordCurvatureRate S act A i y * ((s * X j) * (s * X (j - i))) := by ring
          _ ≤ (4 * N * c i) * (Real.sqrt (Q j) * Real.sqrt (Q (j - i))) :=
            mul_le_mul (hrate i)
              (mul_le_mul (hu j) (hu _) (mul_nonneg hs (Real.sqrt_nonneg _))
                (Real.sqrt_nonneg _)) (by dsimp [X]; positivity)
              (mul_nonneg (by exact mul_nonneg (by norm_num) hN) (hc i))
          _ = _ := by ring
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by exact mul_nonneg (by norm_num) hN)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ j))
          (fun i _ _ => mul_nonneg (hc i) (by positivity))
  rw [mul_left_comm]
  exact (mul_le_mul hpow hsum (by
    apply mul_nonneg (sq_nonneg _)
    exact Finset.sum_nonneg fun i _ => by unfold scalarWordCurvatureRate; dsimp [X]; positivity)
    (by norm_num)).trans_eq (by ring)

private theorem difference_potential_work_bound (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    {A : Torus2 → OneFormVal 𝔤} {d q : Torus2 → OneFormVal E}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    (hq' : ContDiff ℝ (⊤ : ℕ∞) (q ∘ torusProj)) (y : Torus2)
    {scl : ℝ} (hscl : 0 < scl) {j : ℕ} (hj : j ≤ 2) (Q c : ℕ → ℝ)
    (hc : ∀ i, 0 ≤ c i)
    (hrate : ∀ i, scalarWordCurvatureRate S act A i y ≤ 4 * differenceActionNorm act * c i)
    (hDr : ∀ i, Real.sqrt (covariantWordEnergy (oneFormAct act) A d i y) ≤ Real.sqrt (Q i))
    (hZr : ∀ i, Real.sqrt (covariantWordEnergy (oneFormAct act) A q i y) ≤
      2 / scl * Real.sqrt (Q i)) :
    let act' := oneFormAct act
    ((covariantDerivativeWords j).map fun w =>
      inner ℝ (covariantDerivativeWord act' A d w y)
        (covariantDerivativeWord act' A (fun z => curvatureHeatPotential S act A z (q z)) w y)).sum
      ≤ (128 * differenceActionNorm act / scl) *
        ∑ i ∈ Finset.range (j + 1), c i * (Real.sqrt (Q j) * Real.sqrt (Q (j - i))) := by
  intro act'
  let M := ∑ i ∈ Finset.range (j + 1), c i * (Real.sqrt (Q j) * Real.sqrt (Q (j - i)))
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hc i) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  let N' := differenceActionNorm act
  have hN' : 0 ≤ N' := difference_action_norm_nonneg act
  have hpow' : (2 : ℝ) ^ j ≤ 4 := by
    exact (pow_le_pow_right₀ (by norm_num) hj).trans_eq (by norm_num)
  let T (w : List (Fin 2)) := covariantDerivativeWord act' A
    (fun z => curvatureHeatPotential S act A z (q z)) w y
  have hT (w : List (Fin 2)) (hw : w ∈ covariantDerivativeWords j) :
      inner ℝ (covariantDerivativeWord act' A d w y) (T w) ≤ (32 * N' / scl) * M := by
    have hw' := mem_covariantDerivativeWords_iff.mp hw
    have hn := norm_covariantDerivativeWord_curvatureHeatPotential_le S act hact hA hq' w y
    rw [hw'] at hn
    have hU : ‖covariantDerivativeWord act' A d w y‖ ≤ Real.sqrt (Q j) := by
      refine (Real.le_sqrt_of_sq_le (norm_sq_covariantDerivativeWord_le_energy act' A d y w)).trans
        ?_
      rw [hw']
      exact hDr j
    have hF : ‖T w‖ ≤ 4 * ∑ i ∈ Finset.range (j + 1),
        (4 * N' * c i) * (2 / scl * Real.sqrt (Q (j - i))) := by
      refine hn.trans (mul_le_mul hpow' (Finset.sum_le_sum (fun i _ => ?_))
        (Finset.sum_nonneg (fun i _ => by unfold scalarWordCurvatureRate; positivity))
        (by norm_num))
      exact mul_le_mul (hrate i) (hZr _) (Real.sqrt_nonneg _)
        (mul_nonneg (by positivity) (hc i))
    refine (real_inner_le_norm _ _).trans
      ((mul_le_mul hU hF (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
    dsimp only [M]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h := List.sum_le_sum (g := fun _ => (32 * N' / scl) * M) hT
  simp only [List.map_const', List.sum_replicate, nsmul_eq_mul,
    difference_word_count, Nat.cast_pow, Nat.cast_ofNat] at h
  refine h.trans ((mul_le_mul_of_nonneg_right hpow' (by positivity)).trans_eq ?_)
  ring

private theorem difference_scaled_sum_word_norm (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {A : Torus2 → OneFormVal 𝔤} {d p q : Torus2 → E} (hq : q = d + p)
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    (hd : ContDiff ℝ (⊤ : ℕ∞) (d ∘ torusProj))
    (hp : ContDiff ℝ (⊤ : ℕ∞) (p ∘ torusProj))
    {scl : ℝ} (hscl : 0 < scl) (hscl₁ : scl ≤ 1) (y : Torus2) (i : ℕ) :
    let Q := covariantWordEnergy act A d i y + scl ^ 2 * covariantWordEnergy act A p i y
    Real.sqrt (covariantWordEnergy act A q i y) ≤ 2 / scl * Real.sqrt Q := by
  intro Q
  let Z := covariantWordEnergy act A q i y
  have hQ : 0 ≤ Q := add_nonneg (covariantWordEnergy_nonneg act A d i y)
    (mul_nonneg (sq_nonneg _) (covariantWordEnergy_nonneg act A p i y))
  have hZ : scl ^ 2 * Z ≤ 2 * Q := by
    have hword (w : List (Fin 2)) :
        scl ^ 2 * ‖covariantDerivativeWord act A q w y‖ ^ 2 ≤
          2 * ‖covariantDerivativeWord act A d w y‖ ^ 2 +
          2 * scl ^ 2 * ‖covariantDerivativeWord act A p w y‖ ^ 2 := by
      rw [hq, difference_word_add act hA hd hp w, Pi.add_apply]
      generalize covariantDerivativeWord act A d w y = u
      generalize covariantDerivativeWord act A p w y = v
      have h := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2) (sq_nonneg scl)
      have h' := mul_nonneg (sq_nonneg scl) (sq_nonneg (‖u‖ - ‖v‖))
      have h'' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hscl.le hscl₁ 2) (sq_nonneg ‖u‖)
      nlinarith only [h, h', h'']
    have h := List.sum_le_sum (l := covariantDerivativeWords i) fun w _ => hword w
    simpa only [Q, Z, covariantWordEnergy, List.sum_map_mul_left, List.sum_map_add, mul_add,
      mul_assoc] using h
  apply (mul_le_mul_iff_right₀ hscl).mp
  have hEq : scl * (2 / scl * Real.sqrt Q) = 2 * Real.sqrt Q := by
    field_simp [hscl.ne']
  rw [hEq]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  have hZn : 0 ≤ Z := covariantWordEnergy_nonneg act A q i y
  rw [mul_pow, mul_pow, Real.sq_sqrt hZn, Real.sq_sqrt hQ]
  nlinarith only [hZ, hQ]

private theorem difference_rate_le (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤) (y : Torus2)
    (i : ℕ) (c : ℝ) (hc : ((covariantDerivativeWords i).map fun w =>
      ‖covariantDerivativeWord S.bracket A (fun y => curvature S A y 0 1) w y‖).sum ≤ c) :
    scalarWordCurvatureRate S act A i y ≤ 4 * differenceActionNorm act * c := by
  refine (scalarWordCurvatureRate_le_twoFormNorm_sum S act (fun _ => A) i 0 y).trans ?_
  simp only [twoFormNorm_twoFormDerivativeWord_curvature]
  exact mul_le_mul_of_nonneg_left hc
    (mul_nonneg (by norm_num) (difference_action_norm_nonneg act))

private theorem difference_work_arithmetic {N N' scl M d p w : ℝ}
    (hN : 0 ≤ N) (hN' : 0 ≤ N') (hscl : 0 < scl) (hscl₁ : scl ≤ 1) (hM : 0 ≤ M)
    (hd : d ≤ 64 * N * M) (hp : p ≤ 64 * N * M) (hw : w ≤ 128 * N' / scl * M) :
    2 * (d + p + w) ≤ (512 * (1 + N' + N) / scl) * M := by
  have hk : 256 * N + 256 * N' / scl ≤ 512 * (1 + N' + N) / scl := by
    apply (le_div_iff₀ hscl).mpr
    have h := mul_le_mul_of_nonneg_left hscl₁ hN
    rw [add_mul, div_mul_cancel₀ _ hscl.ne']
    nlinarith only [h, hN, hN']
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hk hM)
  calc
    _ ≤ 2 * (64 * N * M + 64 * N * M + 128 * N' / scl * M) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hd hp) hw) zero_le_two
    _ = _ := by ring

private theorem difference_work_bound (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    {A : Torus2 → OneFormVal 𝔤} {d p q : Torus2 → OneFormVal E} (hq : q = d + p)
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    (hd : ContDiff ℝ (⊤ : ℕ∞) (d ∘ torusProj))
    (hp : ContDiff ℝ (⊤ : ℕ∞) (p ∘ torusProj))
    {scl : ℝ} (hscl : 0 < scl) (hscl₁ : scl ≤ 1) (y : Torus2) {j : ℕ} (hj : j ≤ 2)
    (c : ℕ → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hcF : ∀ i, ((covariantDerivativeWords i).map fun w =>
      ‖covariantDerivativeWord S.bracket A (fun y => curvature S A y 0 1) w y‖).sum ≤ c i) :
    let act' := oneFormAct act
    let Q := fun i => covariantWordEnergy act' A d i y + scl ^ 2 * covariantWordEnergy act' A p i y
    let W := covariantWordForcingWork S act' A d j y +
      scl ^ 2 * covariantWordForcingWork S act' A p j y +
      ((covariantDerivativeWords j).map fun w =>
        inner ℝ (covariantDerivativeWord act' A d w y)
          (covariantDerivativeWord act' A
            (fun z => curvatureHeatPotential S act A z (q z)) w y)).sum
    2 * W ≤ (differenceActionBound act / scl) *
      ∑ i ∈ Finset.range (j + 1), c i * (Real.sqrt (Q j) * Real.sqrt (Q (j - i))) := by
  intro act' Q W
  let M := ∑ i ∈ Finset.range (j + 1), c i * (Real.sqrt (Q j) * Real.sqrt (Q (j - i)))
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hc i) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  let D (i : ℕ) := covariantWordEnergy act' A d i y
  let P (i : ℕ) := covariantWordEnergy act' A p i y
  let Z (i : ℕ) := covariantWordEnergy act' A q i y
  have hD (i : ℕ) : 0 ≤ D i := covariantWordEnergy_nonneg _ _ _ _ _
  have hP (i : ℕ) : 0 ≤ P i := covariantWordEnergy_nonneg _ _ _ _ _
  have hDr (i : ℕ) : Real.sqrt (D i) ≤ Real.sqrt (Q i) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (hP _)))
  have hPr (i : ℕ) : scl * Real.sqrt (P i) ≤ Real.sqrt (Q i) := by
    have hEq : scl * Real.sqrt (P i) = Real.sqrt (scl ^ 2 * P i) := by
      rw [Real.sqrt_mul (sq_nonneg scl), Real.sqrt_sq hscl.le]
    rw [hEq]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (hD _))
  have hZr (i : ℕ) : Real.sqrt (Z i) ≤ 2 / scl * Real.sqrt (Q i) :=
    difference_scaled_sum_word_norm act' hq hA hd hp hscl hscl₁ y i
  let N := differenceActionNorm act'
  let N' := differenceActionNorm act
  have hN : 0 ≤ N := difference_action_norm_nonneg act'
  have hN' : 0 ≤ N' := difference_action_norm_nonneg act
  have hrate (i : ℕ) : scalarWordCurvatureRate S act' A i y ≤ 4 * N * c i :=
    difference_rate_le S act' A y i (c i) (hcF i)
  have hrate' (i : ℕ) : scalarWordCurvatureRate S act A i y ≤ 4 * N' * c i :=
    difference_rate_le S act A y i (c i) (hcF i)
  have hcomm (u : Torus2 → OneFormVal E) (s : ℝ) (hs : 0 ≤ s)
      (hu : ∀ i, s * Real.sqrt (covariantWordEnergy act' A u i y) ≤ Real.sqrt (Q i)) :
      s ^ 2 * covariantWordForcingWork S act' A u j y ≤ 64 * N * M :=
    difference_commutator_bound S act' A u y hj s hs Q c hc hrate hu
  have hdW : covariantWordForcingWork S act' A d j y ≤ 64 * N * M := by
    simpa only [one_pow, one_mul] using hcomm d 1 zero_le_one
      (fun i => by simpa only [one_mul] using hDr i)
  have hpW := hcomm p scl hscl.le hPr
  have hq' : ContDiff ℝ (⊤ : ℕ∞) (q ∘ torusProj) := by rw [hq]; exact hd.add hp
  have hTW := difference_potential_work_bound S act hact hA hq' y hscl hj
    Q c hc hrate' hDr hZr
  exact difference_work_arithmetic (N := N) (N' := N') (M := M) hN hN' hscl hscl₁ hM hdW hpW hTW

private theorem difference_scaled_rows
    {a c b : ℝ} (hac : a < c) (hcb : c < b) (x : Torus2)
    (Q W : ℕ → ℝ → Torus2 → ℝ) (f : ℕ → ℝ → ℝ)
    (hQ : ∀ j, Continuous (fun z : Icc a c × Torus2 => Q j z.1 z.2))
    (hW : ∀ j, Continuous (fun z : Icc a c × Torus2 => W j z.1 z.2))
    (hQ₀ : ∀ j r y, r ∈ Icc a c → 0 ≤ Q j r y)
    (hf : ∀ i, ContinuousOn (f i) (Icc a c)) (hf₀ : ∀ i r, 0 ≤ f i r)
    {ρ χ H : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1 / 4) (hχ : χ = 0 ∨ χ = 1) (hH : 0 ≤ H)
    (hwork : ∀ j ≤ 2, ∀ r ∈ Ioo a c, ∀ y,
      2 * W j r y ≤ H * ∑ i ∈ Finset.range (j + 1),
        f i r * (Real.sqrt (Q j r y) * Real.sqrt (Q (j - i) r y))) :
    let K := fun r y => torusHeatKernel (b - r) (x - y)
    let J := fun j r => ∫ y, K r y * Q j r y
    let η := fun r => ρ * (r - a)
    let R := fun r => H * f 0 r + H ^ 2 * η r * f 0 r ^ 2 +
      2 * H * Real.sqrt (η r) * f 1 r + H * χ * η r * f 2 r
    (∀ j ≤ 2, ∀ r ∈ Ioo a c, HasDerivAt (J j)
      (2 * ∫ y, K r y * (W j r y - Q (j + 1) r y)) r) →
    J 0 c + η c * J 1 c + χ * η c ^ 2 * J 2 c +
        (∫ r in a..c, J 1 r + η r * J 2 r + χ * η r ^ 2 * J 3 r) ≤
      Real.exp (∫ r in a..c, R r) * J 0 a := by
  intro K J η R hJ
  let P (r : ℝ) (y : Torus2) := Q 0 r y + η r * Q 1 r y + (χ * η r ^ 2) * Q 2 r y
  let D (r : ℝ) (y : Torus2) := Q 1 r y + η r * Q 2 r y + (χ * η r ^ 2) * Q 3 r y
  let L (r : ℝ) (y : Torus2) := 2 * W 0 r y + η r * (2 * W 1 r y) +
    (χ * η r ^ 2) * (2 * W 2 r y) + ρ * Q 1 r y + (2 * ρ * χ * η r) * Q 2 r y
  let P₀ (r : ℝ) := J 0 r + η r * J 1 r + χ * η r ^ 2 * J 2 r
  let D₀ (r : ℝ) := J 1 r + η r * J 2 r + χ * η r ^ 2 * J 3 r
  have hχ₀ : 0 ≤ χ := by rcases hχ with rfl | rfl <;> norm_num
  have hη : Continuous η := continuous_const.mul (continuous_id.sub continuous_const)
  have hη₀ (r : ℝ) (hr : r ∈ Icc a c) : 0 ≤ η r :=
    mul_nonneg hρ (sub_nonneg.mpr hr.1)
  have hKs := lateHeatRow_backwardWeight (a := a) hcb x
  have hK := continuous_torusLift_slab (f := K) hKs.1.continuousOn
  have hJc (j : ℕ) : ContinuousOn (J j) (Icc a c) := difference_row_continuous (hK.mul (hQ j))
  have hJ₀ (j : ℕ) (r : ℝ) (hr : r ∈ Icc a c) : 0 ≤ J j r :=
    integral_nonneg fun y => mul_nonneg (hKs.2.2 r hr y) (hQ₀ j r y hr)
  have hR : ContinuousOn R (Icc a c) := by
    dsimp only [R]
    fun_prop
  have hR₀ (r : ℝ) (hr : r ∈ Icc a c) : 0 ≤ R r := by
    dsimp only [R]
    have hηn := hη₀ r hr
    have h0 := hf₀ 0 r
    have h1 := hf₀ 1 r
    have h2 := hf₀ 2 r
    positivity
  change P₀ c + (∫ r in a..c, D₀ r) ≤ _ * J 0 a
  have hPa : P₀ a = J 0 a := by simp [P₀, η]
  rw [← hPa]
  apply difference_integrating_factor hac (e := P₀) (d := D₀) (α := R)
  · dsimp only [P₀]
    fun_prop
  · dsimp only [D₀]
    fun_prop
  · exact hR
  · intro r hr
    dsimp only [D₀]
    have := hη₀ r hr
    have h1 := hJ₀ 1 r hr
    have h2 := hJ₀ 2 r hr
    have h3 := hJ₀ 3 r hr
    positivity
  · exact hR₀
  intro r hr
  let I (g : Torus2 → ℝ) := ∫ y, K r y * g y
  have hmem := Ioo_subset_Icc_self hr
  have hSlice : Continuous (fun y : Torus2 => (⟨r, hmem⟩, y) : Torus2 → Icc a c × Torus2) :=
    continuous_const.prodMk continuous_id
  have hKr : Continuous (K r) := hK.comp hSlice
  have hQr (j : ℕ) : Continuous (Q j r) := (hQ j).comp hSlice
  have hWr (j : ℕ) : Continuous (W j r) := (hW j).comp hSlice
  have hIadd {g h : Torus2 → ℝ} (hg : Continuous g) (hh : Continuous h) :
      I (fun y => g y + h y) = I g + I h := by
    dsimp only [I]
    simp_rw [mul_add]
    exact integral_add ((hKr.mul hg).integrable_of_hasCompactSupport (.of_compactSpace _))
      ((hKr.mul hh).integrable_of_hasCompactSupport (.of_compactSpace _))
  have hIsub {g h : Torus2 → ℝ} (hg : Continuous g) (hh : Continuous h) :
      I (fun y => g y - h y) = I g - I h := by
    dsimp only [I]
    simp_rw [mul_sub]
    exact integral_sub ((hKr.mul hg).integrable_of_hasCompactSupport (.of_compactSpace _))
      ((hKr.mul hh).integrable_of_hasCompactSupport (.of_compactSpace _))
  have hImul (m : ℝ) (g : Torus2 → ℝ) : I (fun y => m * g y) = m * I g := by
    dsimp only [I]
    simp_rw [mul_left_comm (K r _)]
    exact integral_const_mul m _
  have hP : I (P r) = P₀ r := by
    dsimp only [P, P₀]
    simp (disch := fun_prop) only [hIadd, hImul, show ∀ j, I (Q j r) = J j r from fun _ => rfl]
  have hD : I (D r) = D₀ r := by
    dsimp only [D, D₀]
    simp (disch := fun_prop) only [hIadd, hImul, show ∀ j, I (Q j r) = J j r from fun _ => rfl]
  have hηd : HasDerivAt η ρ r := by
    simpa only [mul_one] using ((hasDerivAt_id' r).sub_const a).const_mul ρ
  have hDeriv := ((hJ 0 (by decide) r hr).add (hηd.mul (hJ 1 (by decide) r hr))).add
    (((hηd.pow 2).const_mul χ).mul (hJ 2 (by decide) r hr))
  refine ⟨I (L r) - 2 * D₀ r, hDeriv.congr_deriv ?_, ?_⟩
  · dsimp only [L, D₀]
    have hInt (j : ℕ) : (∫ y, K r y * (W j r y - Q (j + 1) r y)) =
        I (fun y => W j r y - Q (j + 1) r y) := rfl
    simp (disch := fun_prop) only [hInt, hIadd, hIsub, hImul, Pi.pow_apply, Nat.reduceAdd,
      show ∀ j, I (Q j r) = J j r from fun _ => rfl]
    ring
  have hp (y : Torus2) : L r y ≤ D r y + R r * P r y := by
    have h0 := hwork 0 (by decide) r hr y
    have h1 := hwork 1 (by decide) r hr y
    have h2 := hwork 2 (by decide) r hr y
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
      Nat.sub_self, show 2 - 1 = (1 : ℕ) by decide,
      Real.mul_self_sqrt (hQ₀ _ r y hmem)] at h0 h1 h2
    have zsq := Real.sq_sqrt (hη₀ r hmem)
    have zfour : (Real.sqrt (η r)) ^ 4 = η r ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, zsq]
    have hl := difference_weighted_work (Real.sqrt_nonneg (η r)) hρ' hχ hH
      (hf₀ 0 r) (hf₀ 1 r) (hf₀ 2 r) (hQ₀ 0 r y hmem) (hQ₀ 1 r y hmem) (hQ₀ 2 r y hmem)
      h0 h1 h2
    dsimp only at hl
    rw [zfour, zsq] at hl
    dsimp only [L, D, R, P]
    linarith only [hl, mul_nonneg (mul_nonneg hχ₀ (sq_nonneg (η r))) (hQ₀ 3 r y hmem)]
  have hLip : I (L r) ≤ I (fun y => D r y + R r * P r y) :=
    integral_mono ((hKr.mul (by dsimp only [L]; fun_prop :
      Continuous (L r))).integrable_of_hasCompactSupport (.of_compactSpace _))
      ((hKr.mul (by dsimp only [D, P]; fun_prop :
        Continuous (fun y => D r y + R r * P r y))).integrable_of_hasCompactSupport
        (.of_compactSpace _))
      (fun y => mul_le_mul_of_nonneg_left (hp y) (hKs.2.2 r hmem y))
  have hDc : Continuous (D r) := by dsimp only [D]; fun_prop
  have hPc : Continuous (P r) := by dsimp only [P]; fun_prop
  have hSum : I (fun y => D r y + R r * P r y) = D₀ r + R r * P₀ r := by
    rw [hIadd hDc (hPc.const_mul _), hImul, hP, hD]
  rw [hSum] at hLip
  linarith only [hLip]

/-- Internal. Bound a cutoff rate integral by its integral up to the pole. -/
theorem difference_prefix_le_internal {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hf₀ : ∀ r ∈ Icc a b, 0 ≤ f r) :
    (∫ r in a..c, f r) ≤ ∫ r in a..b, f r :=
  intervalIntegral.integral_mono_interval le_rfl hac hcb
    (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => hf₀ r (Ioc_subset_Icc_self hr))
    (hf.intervalIntegrable_of_Icc (hac.trans hcb))

/-- Internal. Integrate the coupled rate using the weighted curvature budget. -/
theorem difference_rate_budget {a b M A s : ℝ} (hab : a < b) (hM : 0 ≤ M)
    (hs : 0 < s) (hAs : A ≤ s) (f : ℕ → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i))
    {χ : ℝ} (hχ : χ = 0 ∨ χ = 1)
    (h₀ : (∫ r in a..b, f 0 r) ≤ A)
    (h₁ : (∫ r in a..b, Real.sqrt (r - a) * f 1 r) ≤ A)
    (h₂ : χ = 1 → (∫ r in a..b, (r - a) * f 2 r) ≤ A)
    (hSq : Real.sqrt (∫ r in a..b, (r - a) * f 0 r ^ 2) ≤ A) :
    let σ := (2 * (1 + s))⁻¹
    let H := M / (s / (1 + s))
    let η := fun r => σ ^ 2 * (r - a)
    let R := fun r => H * f 0 r + H ^ 2 * η r * f 0 r ^ 2 +
      2 * H * Real.sqrt (η r) * f 1 r + H * χ * η r * f 2 r
    (∫ r in a..b, R r) ≤ M * (∫ r in a..b, f 0 r) + (M ^ 2 + 4 * M) := by
  intro σ H η R
  have h1s : 0 < 1 + s := by linarith
  have hσ : 0 < σ := inv_pos.mpr (by positivity)
  have hσ₁ : σ ≤ 1 := (inv_le_one₀ (by positivity : (0 : ℝ) < 2 * (1 + s))).mpr (by linarith)
  have hH : 0 ≤ H := div_nonneg hM (div_nonneg hs.le h1s.le)
  have hbudget : H * σ * A ≤ M := by
    calc
      _ ≤ H * σ * s := mul_le_mul_of_nonneg_left hAs (mul_nonneg hH hσ.le)
      _ = M / 2 := by dsimp only [H, σ]; field_simp
      _ ≤ M := by linarith
  have hbudget₂ : H * σ ^ 2 * A ≤ M := calc
    _ = σ * (H * σ * A) := by ring
    _ ≤ σ * M := mul_le_mul_of_nonneg_left hbudget hσ.le
    _ ≤ M := mul_le_of_le_one_left hM hσ₁
  let L := ∫ r in a..b, f 0 r
  let G := ∫ r in a..b, (r - a) * f 0 r ^ 2
  have hG : 0 ≤ G := intervalIntegral.integral_nonneg hab.le fun r hr =>
    mul_nonneg (sub_nonneg.mpr hr.1) (sq_nonneg _)
  have hTerm₀ : H * L ≤ M * L + M := by
    have hLs : L / s ≤ 1 := (div_le_iff₀ hs).mpr (by simpa only [one_mul] using h₀.trans hAs)
    calc
      _ = M * L + M * (L / s) := by dsimp only [H]; field_simp; ring
      _ ≤ _ := by simpa only [mul_one] using add_le_add_right (mul_le_mul_of_nonneg_left hLs hM) _
  have hTerm₁ : (H ^ 2 * σ ^ 2) * G ≤ M ^ 2 := by
    calc
      _ = (H * σ * Real.sqrt G) ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt hG]
      _ ≤ M ^ 2 := pow_le_pow_left₀ (by positivity)
        ((mul_le_mul_of_nonneg_left hSq (mul_nonneg hH hσ.le)).trans hbudget) 2
  have hTerm₂ : (2 * H * σ) * (∫ r in a..b, Real.sqrt (r - a) * f 1 r) ≤ 2 * M := by
    calc
      _ ≤ (2 * H * σ) * A := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ ≤ _ := by linarith only [hbudget]
  have hTerm₃ : (H * χ * σ ^ 2) * (∫ r in a..b, (r - a) * f 2 r) ≤ M := by
    rcases hχ with h|h
    · simpa only [h, mul_zero, zero_mul] using hM
    · simp only [h, mul_one]
      exact (mul_le_mul_of_nonneg_left (h₂ h) (by positivity)).trans hbudget₂
  have hc₀ : Continuous (fun r => H * f 0 r) := (hf 0).const_mul _
  have hc₁ : Continuous (fun r => (H ^ 2 * σ ^ 2) * ((r - a) * f 0 r ^ 2)) :=
    ((continuous_sub_right a).mul ((hf 0).pow 2)).const_mul _
  have hc₂ : Continuous (fun r => (2 * H * σ) * (Real.sqrt (r - a) * f 1 r)) :=
    ((Real.continuous_sqrt.comp (continuous_sub_right a)).mul (hf 1)).const_mul _
  have hc₃ : Continuous (fun r => (H * χ * σ ^ 2) * ((r - a) * f 2 r)) :=
    ((continuous_sub_right a).mul (hf 2)).const_mul _
  have hEq : (∫ r in a..b, R r) = H * L + (H ^ 2 * σ ^ 2) * G +
      (2 * H * σ) * (∫ r in a..b, Real.sqrt (r - a) * f 1 r) +
      (H * χ * σ ^ 2) * (∫ r in a..b, (r - a) * f 2 r) := calc
    _ = ∫ r in a..b, H * f 0 r + (H ^ 2 * σ ^ 2) * ((r - a) * f 0 r ^ 2) +
          (2 * H * σ) * (Real.sqrt (r - a) * f 1 r) +
          (H * χ * σ ^ 2) * ((r - a) * f 2 r) := by
      apply intervalIntegral.integral_congr
      intro r _
      dsimp only [R, η]
      rw [Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
      ring
    _ = _ := by
      have h₃ := intervalIntegral.integral_add (μ := volume)
        (((hc₀.add hc₁).add hc₂).intervalIntegrable a b)
        (hc₃.intervalIntegrable a b)
      have h₂ := intervalIntegral.integral_add (μ := volume)
        ((hc₀.add hc₁).intervalIntegrable a b)
        (hc₂.intervalIntegrable a b)
      have h₁ := intervalIntegral.integral_add (μ := volume) (hc₀.intervalIntegrable a b)
        (hc₁.intervalIntegrable a b)
      simp only [Pi.add_apply] at h₃ h₂ h₁
      rw [h₃, h₂, h₁]
      simp only [intervalIntegral.integral_const_mul, L, G]
  rw [hEq]
  linarith only [hTerm₀, hTerm₁, hTerm₂, hTerm₃]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Internal. Rewrite a continuous squared heat-row slice as a real integral. -/
theorem difference_slice_eq_internal {b r : ℝ} (hr : r < b) (x : Torus2)
    (u : ℝ → Torus2 → E) (hu : Continuous (u r)) :
    heatRowSliceSq b x u r =
      ENNReal.ofReal (∫ y, torusHeatKernel (b - r) (x - y) * ‖u r y‖ ^ 2) := by
  have hK := (continuous_torusHeatKernel (sub_pos.mpr hr)).comp
    (continuous_const.sub continuous_id : Continuous (fun y : Torus2 => x - y))
  unfold heatRowSliceSq
  symm
  exact ofReal_integral_eq_lintegral_ofReal
    ((hK.mul (hu.norm.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _))
    (ae_of_all _ fun y => mul_nonneg (torusHeatKernel_pos (sub_pos.mpr hr) _).le (sq_nonneg _))

private theorem difference_lintegral_prefix {a b : ℝ} {g : ℝ → ℝ≥0∞} {M : ℝ≥0∞}
    (hab : a < b) (h : ∀ c ∈ Ioo a b, (∫⁻ r in Ioo a c, g r) ≤ M) :
    (∫⁻ r in Ioo a b, g r) ≤ M := by
  obtain ⟨v, hmon, hmem, hlim⟩ := exists_seq_strictMono_tendsto' hab
  have hu : (⋃ i, Ioo a (v i)) = Ioo a b := by
    refine Subset.antisymm (iUnion_subset fun i => Ioo_subset_Ioo_right (hmem i).2.le) ?_
    intro r hr
    obtain ⟨i, hi⟩ := (hlim.eventually (Ioi_mem_nhds hr.2)).exists
    exact mem_iUnion.mpr ⟨i, hr.1, hi⟩
  rw [← hu, setLIntegral_iUnion_of_directed g]
  · exact iSup_le fun i => h (v i) (hmem i)
  · exact fun i j => ⟨max i j, Ioo_subset_Ioo_right (hmon.monotone (le_max_left i j)),
      Ioo_subset_Ioo_right (hmon.monotone (le_max_right i j))⟩

/-- Internal transfer from squared word energies on fixed-pole cutoffs to the open-row
energy and dissipation. -/
theorem difference_word_energy_cutoffs
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {a b : ℝ} (hab : a < b) (x : Torus2) (k : ℕ)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → E}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc a b ×ˢ univ))
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Icc a b ×ˢ univ))
    {M : ℝ} (hM : 0 ≤ M) :
    let K := fun r y => torusHeatKernel (b - r) (x - y)
    let Q := fun j r => ∫ y, K r y * covariantWordEnergy act (B r) (u r) j y
    (∀ r ∈ Ioo a b, (r - a) ^ k * Q k r ≤ M ^ 2) →
    (∀ c ∈ Ioo a b, (∫ r in a..c, (r - a) ^ k * Q (k + 1) r) ≤ M ^ 2) →
    heatRowWordEnergy act B u a b x k ≤ ENNReal.ofReal ((2 : ℝ) ^ (k + 1) * M) := by
  intro K Q hE hD
  let U (w : List (Fin 2)) (r : ℝ) := covariantDerivativeWord act (B r) (u r) w
  have hUc (w : List (Fin 2)) :=
    continuous_torusLift_slab (f := U w)
      (contDiffOn_covariantDerivativeWord act hab hB hu w).continuousOn
  have hQc (j : ℕ) : Continuous (fun z : Icc a b × Torus2 =>
      covariantWordEnergy act (B z.1) (u z.1) j z.2) :=
    backwardWord_continuous_list _ fun w _ => (hUc w).norm.pow 2
  have hQn (j : ℕ) (r : ℝ) (hr : r < b) : 0 ≤ Q j r :=
    integral_nonneg fun y => mul_nonneg (torusHeatKernel_pos (sub_pos.mpr hr) _).le
      (covariantWordEnergy_nonneg _ _ _ _ _)
  let g (j : ℕ) (r : ℝ) := ENNReal.ofReal ((r - a) ^ k * Q j r)
  have hg (j : ℕ) (r : ℝ) (hr : r ∈ Ico a b) :
      g j r = ENNReal.ofReal ((r - a) ^ k) *
        ∫⁻ y, ENNReal.ofReal (K r y * covariantWordEnergy act (B r) (u r) j y) := by
    have hK := (continuous_torusHeatKernel (sub_pos.mpr hr.2)).comp
      (continuous_const.sub continuous_id : Continuous (fun y : Torus2 => x - y))
    have hC := (hQc j).comp (continuous_const (y := (⟨r, hr.1, hr.2.le⟩ : Icc a b))
      |>.prodMk continuous_id)
    dsimp only [g]
    rw [ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hr.1) _)]
    congr 1
    exact ofReal_integral_eq_lintegral_ofReal
      ((hK.mul hC).integrable_of_hasCompactSupport (.of_compactSpace _))
      (ae_of_all _ fun y => mul_nonneg (torusHeatKernel_pos (sub_pos.mpr hr.2) _).le
        (covariantWordEnergy_nonneg _ _ _ _ _))
  have hDg : (∫⁻ r in Ioo a b, g (k + 1) r) ≤ ENNReal.ofReal (M ^ 2) := by
    apply difference_lintegral_prefix hab
    intro c hc
    have hK := continuous_torusLift_slab (f := K)
      (lateHeatRow_backwardWeight (a := a) hc.2 x).1.continuousOn
    have hinc : Continuous (fun z : Icc a c × Torus2 =>
        (Set.inclusion (Icc_subset_Icc_right hc.2.le) z.1, z.2) : _ → Icc a b × Torus2) :=
      (continuous_inclusion _).prodMap continuous_id
    have hC : ContinuousOn (fun r => (r - a) ^ k * Q (k + 1) r) (Icc a c) :=
      ((continuous_sub_right a).pow k).continuousOn.mul
        (difference_row_continuous (hK.mul ((hQc _).comp hinc)))
    change (∫⁻ r in Ioo a c, ENNReal.ofReal ((r - a) ^ k * Q (k + 1) r)) ≤ _
    rw [restrict_Ioo_eq_restrict_Ioc, ← ofReal_integral_eq_lintegral_ofReal
      (hC.intervalIntegrable_of_Icc hc.1.le).1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr =>
        mul_nonneg (pow_nonneg (sub_nonneg.mpr hr.1.le) _) (hQn _ r (hr.2.trans_lt hc.2))),
      ← intervalIntegral.integral_of_le hc.1.le]
    exact ENNReal.ofReal_le_ofReal (hD c hc)
  have hRoot : ENNReal.ofReal (M ^ 2) ^ (1 / 2 : ℝ) = ENNReal.ofReal M := by
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg M) (by norm_num),
      ← Real.sqrt_eq_rpow, Real.sqrt_sq hM]
  unfold heatRowWordEnergy
  have h := List.sum_le_sum (l := covariantDerivativeWords k) (g := fun _ =>
    ENNReal.ofReal M + ENNReal.ofReal M) (fun w hw => show
      essSup (fun r => (ENNReal.ofReal ((r - a) ^ k) * heatRowSliceSq b x (U w) r) ^
        (1 / 2 : ℝ)) (volume.restrict (Ioo a b)) +
      (∫⁻ r in Ioo a b, ENNReal.ofReal ((r - a) ^ k) * ∑ j : Fin 2,
        heatRowSliceSq b x (U (j :: w)) r) ^ (1 / 2 : ℝ) ≤ _ from by
    refine add_le_add (essSup_le_of_ae_le _ (ae_restrict_of_forall_mem measurableSet_Ioo
      fun r hr => ?_)) ?_
    · have h₁ : ENNReal.ofReal ((r - a) ^ k) * heatRowSliceSq b x (U w) r ≤ g k r := by
        rw [hg k r ⟨hr.1.le, hr.2⟩]
        refine mul_le_mul_of_nonneg_left (lintegral_mono fun y => ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left ?_ (torusHeatKernel_pos (sub_pos.mpr hr.2) _).le)) zero_le
        simpa only [U, mem_covariantDerivativeWords_iff.mp hw] using
          norm_sq_covariantDerivativeWord_le_energy act (B r) (u r) y w
      rw [← hRoot]
      exact ENNReal.rpow_le_rpow (h₁.trans (ENNReal.ofReal_le_ofReal (hE r hr))) (by norm_num)
    · rw [← hRoot]
      refine ENNReal.rpow_le_rpow ((setLIntegral_mono' measurableSet_Ioo
        (g := g (k + 1)) fun r hr => ?_).trans hDg) (by norm_num)
      rw [hg _ r ⟨hr.1.le, hr.2⟩]
      apply mul_le_mul_of_nonneg_left _ zero_le
      have hK := (continuous_torusHeatKernel (sub_pos.mpr hr.2)).comp
        (continuous_const.sub continuous_id : Continuous (fun y : Torus2 => x - y))
      have hc (i : Fin 2) : Continuous (U (i :: w) r) := (hUc (i :: w)).comp
        (continuous_const (y := (⟨r, hr.1.le, hr.2.le⟩ : Icc a b)) |>.prodMk continuous_id)
      simp only [heatRowSliceSq]
      rw [← lintegral_finsetSum _ (f := fun i y => ENNReal.ofReal (K r y * ‖U (i :: w) r y‖ ^ 2))
        (fun i _ => (hK.mul ((hc i).norm.pow 2)).measurable.ennreal_ofReal)]
      apply lintegral_mono
      intro y
      dsimp only
      have hK₀ : 0 ≤ K r y := (torusHeatKernel_pos (sub_pos.mpr hr.2) (x - y)).le
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg hK₀ (sq_nonneg _)),
        ← Finset.mul_sum]
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ hK₀
      simp only [covariantWordEnergy, covariantDerivativeWords, difference_word_dissipation, U]
      exact List.single_le_sum
        (fun z hz => by obtain ⟨v, _, rfl⟩ := List.mem_map.mp hz; positivity) _
        (List.mem_map_of_mem hw))
  refine h.trans_eq ?_
  rw [← ENNReal.ofReal_add hM hM]
  simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, difference_word_count,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  push_cast
  ring

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
private theorem difference_word_zero (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔤) (w : List (Fin 2)) :
    covariantDerivativeWord act A (fun _ => 0) w = 0 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [covariantDerivativeWord, ih]
    funext y
    simp [covD, torusPartial]

private theorem difference_row_linear_deriv {a c r : ℝ} (hr : r ∈ Ioo a c)
    (K D P D' P' : ℝ → Torus2 → ℝ) (s : ℝ)
    (hK : Continuous (fun xy : Icc a c × Torus2 => K xy.1 xy.2))
    (hD : Continuous (fun xy : Icc a c × Torus2 => D xy.1 xy.2))
    (hP : Continuous (fun xy : Icc a c × Torus2 => P xy.1 xy.2))
    (hD' : Continuous (fun xy : Icc a c × Torus2 => D' xy.1 xy.2))
    (hP' : Continuous (fun xy : Icc a c × Torus2 => P' xy.1 xy.2))
    (hd : HasDerivAt (fun t => ∫ y, K t y * D t y) (2 * ∫ y, K r y * D' r y) r)
    (hp : HasDerivAt (fun t => ∫ y, K t y * P t y) (2 * ∫ y, K r y * P' r y) r) :
    HasDerivAt (fun t => ∫ y, K t y * (D t y + s * P t y))
      (2 * ∫ y, K r y * (D' r y + s * P' r y)) r := by
  have hslice {F : ℝ → Torus2 → ℝ}
      (hF : Continuous (fun xy : Icc a c × Torus2 => F xy.1 xy.2)) (t : ℝ)
      (ht : t ∈ Icc a c) : Continuous (F t) :=
    hF.comp (continuous_const (y := (⟨t, ht⟩ : Icc a c)) |>.prodMk continuous_id)
  have hlin {F G : ℝ → Torus2 → ℝ}
      (hF : Continuous (fun xy : Icc a c × Torus2 => F xy.1 xy.2))
      (hG : Continuous (fun xy : Icc a c × Torus2 => G xy.1 xy.2)) (t : ℝ)
      (ht : t ∈ Icc a c) :
      (∫ y, K t y * (F t y + s * G t y)) =
        (∫ y, K t y * F t y) + s * (∫ y, K t y * G t y) := by
    have hk := hslice hK t ht
    have hFi : Integrable (fun y => K t y * F t y) :=
      (hk.mul (hslice hF t ht)).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hGi : Integrable (fun y => s * (K t y * G t y)) :=
      ((hk.mul (hslice hG t ht)).const_mul s).integrable_of_hasCompactSupport (.of_compactSpace _)
    simp_rw [mul_add, mul_left_comm (K t _) s]
    rw [integral_add hFi hGi, integral_const_mul]
  refine ((hd.add (hp.const_mul s)).congr_of_eventuallyEq
    (eventuallyEq_of_mem (Icc_mem_nhds hr.1 hr.2) (hlin hD hP))).congr_deriv ?_
  rw [hlin hD' hP' r (Ioo_subset_Icc_self hr)]
  ring

/-- Internal. Scale the componentwise one-form evolution by `scl` on a cutoff before the pole,
so its initial slice enters the squared energy with coefficient `scl ^ 2`. -/
theorem difference_coupled_cutoff (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a c b : ℝ} (hac : a < c) (hcb : c < b) (x : Torus2)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {p q : ℝ → Torus2 → OneFormVal E}
    (hB : IsYMFlowOn S (Icc a c) B)
    (hp : IsClassicalSolOn (fun r => covLapOneForm act (B r)) (Icc a c) p)
    (hq : IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc a c) q)
    {scl ρ χ : ℝ} (hscl : 0 < scl) (hscl₁ : scl ≤ 1) (hχ : χ = 0 ∨ χ = 1)
    (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1 / 4)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, ContinuousOn (f i) (Icc a c))
    (hf₀ : ∀ i r, 0 ≤ f i r)
    (hfF : ∀ i r, r ∈ Icc a c → ∀ y,
      ((covariantDerivativeWords i).map fun w =>
        twoFormNorm (twoFormDerivativeWord S B (fun r => curvature S (B r)) w r y)).sum ≤ f i r) :
    let K := fun r y => torusHeatKernel (b - r) (x - y)
    let act' := oneFormAct act
    let d := fun r y => q r y - p r y
    let E₀ := fun j r => ∫ y, K r y * (covariantWordEnergy act' (B r) (d r) j y +
      scl ^ 2 * covariantWordEnergy act' (B r) (p r) j y)
    let H := differenceActionBound act / scl
    let η := fun r => ρ * (r - a)
    let R := fun r => H * f 0 r + H ^ 2 * η r * f 0 r ^ 2 +
      2 * H * Real.sqrt (η r) * f 1 r + H * χ * η r * f 2 r
    E₀ 0 c + η c * E₀ 1 c + χ * η c ^ 2 * E₀ 2 c +
        (∫ r in a..c, E₀ 1 r + η r * E₀ 2 r + χ * η r ^ 2 * E₀ 3 r) ≤
      Real.exp (∫ r in a..c, R r) * E₀ 0 a := by
  intro K act' d E₀ H η R
  have hH : 0 ≤ H := div_nonneg (by
    unfold differenceActionBound
    have := difference_action_norm_nonneg act
    have := difference_action_norm_nonneg act'
    positivity) hscl.le
  let G (r : ℝ) (y : Torus2) := curvatureHeatPotential S act (B r) y (q r y)
  have hd := difference_classical S act hB hp hq
  have hp' : IsClassicalSolOn (fun r u y => covLap act' (B r) u y + (0 : OneFormVal E))
      (Icc a c) p := by
    refine ⟨hp.1, fun r hr y => ?_⟩
    have hr' := interior_subset hr
    have hA := contDiff_torusLift_slice (f := B) hB.1 hr'
    have hP := contDiff_torusLift_slice (f := p) hp.1 hr'
    simpa only [add_zero, covLap_oneFormAct_eq_covLapOneForm act
      (hA.of_le (by simp)) (hP.of_le (by simp)), act'] using hp.2 r hr y
  let Rd (w : List (Fin 2)) (r : ℝ) (y : Torus2) :=
    scalarHeatWordForcing S act' (B r) (d r) w y + covariantDerivativeWord act' (B r) (G r) w y
  let Rp (w : List (Fin 2)) (r : ℝ) := scalarHeatWordForcing S act' (B r) (p r) w
  have hLie := oneFormAct_bracket S act hact
  have hSk := oneFormAct_skew act hskew
  have hde (w : List (Fin 2)) := difference_word_equation S act' hLie hac hB
    (difference_potential_smooth S act hac hB.1 hq.1) hd w
  have hpe (w : List (Fin 2)) :=
    difference_word_equation S act' hLie hac hB (contDiffOn_const (c := (0 : OneFormVal E))) hp' w
  simp only [difference_word_zero, Pi.zero_apply, add_zero] at hpe
  let Qd (j : ℕ) (r : ℝ) := covariantWordEnergy act' (B r) (d r) j
  let Qp (j : ℕ) (r : ℝ) := covariantWordEnergy act' (B r) (p r) j
  let Q (j : ℕ) (r : ℝ) (y : Torus2) := Qd j r y + scl ^ 2 * Qp j r y
  let W (u : ℝ → Torus2 → OneFormVal E) (F : List (Fin 2) → ℝ → Torus2 → OneFormVal E)
      (j : ℕ) (r : ℝ) (y : Torus2) := ((covariantDerivativeWords j).map fun w =>
    inner ℝ (covariantDerivativeWord act' (B r) (u r) w y) (F w r y)).sum
  let Work (j : ℕ) (r : ℝ) (y : Torus2) := W d Rd j r y + scl ^ 2 * W p Rp j r y
  have hU (u : ℝ → Torus2 → OneFormVal E)
      (hu : ContDiffOn ℝ (⊤ : ℕ∞) (differenceLift u) (Icc a c ×ˢ univ)) (w : List (Fin 2)) :=
    continuous_torusLift_slab (f := fun r => covariantDerivativeWord act' (B r) (u r) w)
      (contDiffOn_covariantDerivativeWord act' hac hB.1 hu w).continuousOn
  have hQc (j : ℕ) (u : ℝ → Torus2 → OneFormVal E)
      (hu : ContDiffOn ℝ (⊤ : ℕ∞) (differenceLift u) (Icc a c ×ˢ univ)) :
      Continuous (fun z : Icc a c × Torus2 => covariantWordEnergy act' (B z.1) (u z.1) j z.2) :=
    backwardWord_continuous_list _ fun w _ => (hU u hu w).norm.pow 2
  have hWc (u : ℝ → Torus2 → OneFormVal E)
      (hu : ContDiffOn ℝ (⊤ : ℕ∞) (differenceLift u) (Icc a c ×ˢ univ))
      (F : List (Fin 2) → ℝ → Torus2 → OneFormVal E)
      (hF : ∀ w, ContinuousOn (differenceLift (F w)) (Icc a c ×ˢ univ)) (j : ℕ) :
      Continuous (fun z : Icc a c × Torus2 => W u F j z.1 z.2) :=
    backwardWord_continuous_list _ (fun w _ =>
      (hU u hu w).inner (continuous_torusLift_slab (f := F w) (hF w)))
  have hWdc j := hWc d hd.1 Rd (fun w => (hde w).1) j
  have hWpc j := hWc p hp.1 Rp (fun w => (hpe w).1) j
  have hWb (j : ℕ) (hj : j ≤ 2) (r : ℝ) (hr : r ∈ Ioo a c) (y : Torus2) :
      2 * Work j r y ≤ H * ∑ i ∈ Finset.range (j + 1),
        f i r * (Real.sqrt (Q j r y) * Real.sqrt (Q (j - i) r y)) := by
    have hr' := Ioo_subset_Icc_self hr
    have h := difference_work_bound S act hact (d := d r) (p := p r) (q := q r)
      (funext fun y => (sub_add_cancel (q r y) (p r y)).symm)
      (contDiff_torusLift_slice (f := B) hB.1 hr')
      (contDiff_torusLift_slice (f := d) hd.1 hr')
      (contDiff_torusLift_slice (f := p) hp.1 hr') hscl hscl₁ y hj (fun i => f i r)
      (fun i => hf₀ i r) (fun i => by
        simpa only [twoFormNorm_twoFormDerivativeWord_curvature] using hfF i r hr' y)
    dsimp only at h
    convert h using 1
    simp only [Work, W, Rd, Rp, G, act', inner_add_right, List.sum_map_add,
      covariantWordForcingWork]
    ring
  have hK := continuous_torusLift_slab (f := K)
    (lateHeatRow_backwardWeight (a := a) hcb x).1.continuousOn
  have hJd (j : ℕ) (_ : j ≤ 2) (r : ℝ) (hr : r ∈ Ioo a c) :
      HasDerivAt (fun t => ∫ y, K t y * Q j t y)
        (2 * ∫ y, K r y * (Work j r y - Q (j + 1) r y)) r := by
    have hdj := difference_word_row_deriv act' hSk hac hcb x hB.1 hd.1 Rd j
      (fun w _ => (hde w).1) (fun w _ => (hde w).2) hr
    have hpj := difference_word_row_deriv act' hSk hac hcb x hB.1 hp.1 Rp j
      (fun w _ => (hpe w).1) (fun w _ => (hpe w).2) hr
    have heq (y : Torus2) : Work j r y - Q (j + 1) r y =
        (W d Rd j r y - Qd (j + 1) r y) + scl ^ 2 * (W p Rp j r y - Qp (j + 1) r y) := by
      dsimp only [Work, Q]
      ring
    simp_rw [heq]
    exact difference_row_linear_deriv hr K (Qd j) (Qp j)
      (fun t y => W d Rd j t y - Qd (j + 1) t y)
      (fun t y => W p Rp j t y - Qp (j + 1) t y) (scl ^ 2)
      hK (hQc j d hd.1) (hQc j p hp.1)
      ((hWdc j).sub (hQc (j + 1) d hd.1)) ((hWpc j).sub (hQc (j + 1) p hp.1)) hdj hpj
  exact difference_scaled_rows hac hcb x Q Work f
    (fun j => (hQc j d hd.1).add ((hQc j p hp.1).const_mul _))
    (fun j => (hWdc j).add ((hWpc j).const_mul _))
    (fun j r y _ => add_nonneg (covariantWordEnergy_nonneg _ _ _ _ _)
      (mul_nonneg (sq_nonneg _) (covariantWordEnergy_nonneg _ _ _ _ _)))
    hf hf₀ hρ hρ₁ hχ hH hWb hJd

end YangMillsGlobal.Proofs

end
