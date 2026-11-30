/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.YMFlow.FlatHeat.Semigroup

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.ProjIcc
import YangMillsGlobal.Analysis.IntegralGronwall
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Prelim.DiamagneticComparison
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel

/-! # Pointwise domination of positive-time covariant heat kernels -/

public section

namespace YangMillsGlobal.Proofs

open Filter MeasureTheory Set
open scoped Topology

variable {𝔨 E : Type*}
    [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Scalar flat heat evolution dominates the norm of a smooth solution of the
homogeneous covariant heat equation on a two-torus slab. -/
theorem norm_le_flatHeatEvolution_of_isClassicalSolOn_covLap
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {s t : ℝ} (hst : s ≤ t) {B : ℝ → Torus2 → OneFormVal 𝔨}
    {u : ℝ → C(Torus2, E)}
    (hB : ∀ r ∈ Ioo s t, ContDiff ℝ 1 (B r ∘ torusProj))
    (hu : IsClassicalSolOn (fun r => covLap act (B r)) (Icc s t) (fun r x => u r x))
    (x : Torus2) :
    ‖u t x‖ ≤ flatHeatEvolution (Real.toNNReal (t - s))
      ((⟨fun v : E => ‖v‖, continuous_norm⟩ : C(E, ℝ)).comp (u s)) x := by
  let nrm : C(E, ℝ) := ⟨fun v => ‖v‖, continuous_norm⟩
  have hzero : nrm.comp (0 : C(Torus2, E)) = 0 := by
    ext y
    simp [nrm]
  have hc := norm_le_flatHeatEvolution_add_of_skew act hskew hst hB
    (hu.1.of_le (by simp)) (G := fun _ => 0) continuousOn_const (fun r hr y => by
      have hd := hu.2 r (by rwa [interior_Icc]) y
      simpa only [ContinuousMap.zero_apply, add_zero] using hd) x
  change ‖u t x‖ ≤ flatHeatEvolution (Real.toNNReal (t - s)) (nrm.comp (u s)) x +
    ∫ r in s..t, flatHeatEvolution (Real.toNNReal (t - r)) (nrm.comp 0) x at hc
  simpa only [hzero, map_zero, ContinuousMap.zero_apply, intervalIntegral.integral_zero, add_zero]
    using hc

omit [FiniteDimensional ℝ E] in
/-- Bundle a classical solution on a closed slab into a continuous path of spatial slices. -/
theorem kernel_bundle_classical {L : ℝ → (Torus2 → E) → Torus2 → E}
    {s t : ℝ} (hst : s ≤ t) {u : ℝ → Torus2 → E}
    (hu : IsClassicalSolOn L (Icc s t) u) :
    ∃ U : ℝ → C(Torus2, E), Continuous U ∧
      (∀ r ∈ Icc s t, (⇑(U r) : Torus2 → E) = u r) ∧
      IsClassicalSolOn L (Icc s t) (fun r x => U r x) := by
  let W : C(Icc s t, C(Torus2, E)) :=
    (⟨fun p => u p.1 p.2, continuous_torusLift_slab hu.1.continuousOn⟩ :
      C(Icc s t × Torus2, E)).curry
  let U := IccExtend hst W
  have hU (r : ℝ) (hr : r ∈ Icc s t) : (⇑(U r) : Torus2 → E) = u r := by
    rw [show U = IccExtend hst W from rfl, IccExtend_of_mem hst W hr]
    rfl
  refine ⟨U, W.continuous.Icc_extend', hU, ⟨hu.1.congr ?_, ?_⟩⟩
  · intro q hq
    exact congrFun (hU q.1 hq.1) (torusProj q.2)
  · intro r hr y
    change HasDerivAt (fun v => U v y) (L r (⇑(U r)) y) r
    rw [hU r (interior_subset hr)]
    refine (hu.2 r hr y).congr_of_eventuallyEq ?_
    filter_upwards [mem_of_superset (isOpen_interior.mem_nhds hr) interior_subset] with v hv
    exact congrFun (hU v hv) y

private theorem norm_kernel_le_of_smooth_tests {K : Torus2 → E →L[ℝ] E}
    {k : Torus2 → ℝ} (hk0 : ∀ y, 0 ≤ k y)
    (hK : ContDiff ℝ (⊤ : ℕ∞) (K ∘ torusProj))
    (hk : ContDiff ℝ (⊤ : ℕ∞) (k ∘ torusProj))
    (hTest : ∀ χ : Torus2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) (χ ∘ torusProj) →
      (∀ y, 0 ≤ χ y) → ∀ z : E, ‖∫ y, K y (χ y • z)‖ ≤ ∫ y, k y * ‖χ y • z‖)
    (y : Torus2) : ‖K y‖ ≤ k y := by
  apply ContinuousLinearMap.opNorm_le_bound _ (hk0 y)
  intro z
  let v := K y z
  let f (w : Torus2) := inner ℝ v (K w z) - k w * ‖z‖ * ‖v‖
  let χ := expNegInvGlue ∘ f
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj) :=
    ((innerSL ℝ v).contDiff.comp ((ContinuousLinearMap.apply ℝ E z).contDiff.comp hK)).sub
      ((hk.mul contDiff_const).mul contDiff_const)
  have hχ : ContDiff ℝ (⊤ : ℕ∞) (χ ∘ torusProj) := expNegInvGlue.contDiff.comp hφ
  have hχ0 (w : Torus2) : 0 ≤ χ w := expNegInvGlue.nonneg _
  have cK := continuous_of_continuous_comp_torusProj hK.continuous
  have ck := continuous_of_continuous_comp_torusProj hk.continuous
  have cf := continuous_of_continuous_comp_torusProj hφ.continuous
  have cχ := continuous_of_continuous_comp_torusProj hχ.continuous
  have hKI : Integrable (fun w => K w (χ w • z)) :=
    (cK.clm_apply (cχ.smul continuous_const)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hkI : Integrable (fun w => k w * ‖χ w • z‖) :=
    (ck.mul (cχ.smul continuous_const).norm).integrable_of_hasCompactSupport (.of_compactSpace _)
  have heq (w : Torus2) :
      f w * χ w = innerSL ℝ v (K w (χ w • z)) - ‖v‖ * (k w * ‖χ w • z‖) := by
    simp only [f, map_smul, innerSL_apply_apply, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (hχ0 w)]
    ring
  have hle : (∫ w, f w * χ w) ≤ 0 := by
    simp_rw [heq]
    rw [integral_sub ((innerSL ℝ v).integrable_comp hKI) (hkI.const_mul ‖v‖),
      (innerSL ℝ v).integral_comp_comm hKI, integral_const_mul, sub_nonpos]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hTest χ hχ hχ0 z) (norm_nonneg _))
  have hnonneg (w : Torus2) : 0 ≤ f w * χ w := by
    rcases le_total (f w) 0 with h | h
    · simp only [χ, Function.comp_apply, expNegInvGlue.zero_of_nonpos h, mul_zero, le_refl]
    · exact mul_nonneg h (hχ0 w)
  have cprod : Continuous (fun w => f w * χ w) := cf.mul cχ
  have hz := (integral_eq_zero_iff_of_nonneg hnonneg
    (cprod.integrable_of_hasCompactSupport (.of_compactSpace _))).mp
    (le_antisymm hle (integral_nonneg hnonneg))
  have hfy : f y ≤ 0 := by
    by_contra! hpos
    have hzy := congrFun ((cprod.ae_eq_iff_eq (volume : Measure Torus2) continuous_zero).mp hz) y
    exact (mul_pos hpos (expNegInvGlue.pos_of_pos hpos)).ne' hzy
  have hsq : ‖v‖ ^ 2 ≤ k y * ‖z‖ * ‖v‖ := by
    simpa only [f, v, real_inner_self_eq_norm_sq, sub_nonpos] using hfy
  by_cases hv : v = 0
  · change ‖v‖ ≤ _
    rw [hv, norm_zero]
    exact mul_nonneg (hk0 _) (norm_nonneg _)
  change ‖v‖ ≤ _
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  exact le_of_mul_le_mul_right (by simpa only [pow_two] using hsq) hp

private theorem smooth_kernel_source_slice
    {L : ℝ → (Torus2 → E) → Torus2 → E} {T : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsFundamentalSolOn L T p) {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    (x : Torus2) :
    ContDiff ℝ (⊤ : ℕ∞) ((fun y => p s y t x) ∘ torusProj) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let q (η : Fin 2 → ℝ) := (s, η, t, ξ)
  have hq : ContDiff ℝ (⊤ : ℕ∞) q :=
    contDiff_const.prodMk (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))
  exact contDiffOn_univ.mp (hp.1.comp hq.contDiffOn (fun _ _ => ⟨hs, hst, ht⟩))

private theorem smooth_flat_kernel_source_slice {r : ℝ} (hr : 0 < r) (x : Torus2) :
    ContDiff ℝ (⊤ : ℕ∞) ((fun y => torusHeatKernel r (x - y)) ∘ torusProj) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let q (y : Fin 2 → ℝ) := (r, ξ - y)
  have hq : ContDiff ℝ (⊤ : ℕ∞) q := contDiff_const.prodMk (contDiff_const.sub contDiff_id)
  have heq : ((fun y => torusHeatKernel r (torusProj ξ - y)) ∘ torusProj) =
      (fun p : ℝ × (Fin 2 → ℝ) => torusHeatKernel p.1 (torusProj p.2)) ∘ q := by
    funext y
    change torusHeatKernel r (torusProj ξ - torusProj y) = torusHeatKernel r (torusProj (ξ - y))
    apply congrArg (torusHeatKernel r)
    funext i
    exact (AddCircle.coe_sub (2 * Real.pi) (ξ i) (y i)).symm
  have hs := contDiffOn_univ.mp
    (contDiffOn_torusHeatKernel_lift.comp hq.contDiffOn (fun _ _ => ⟨hr, mem_univ _⟩))
  rw [heq]
  exact hs

/-- The actual operator kernel of the homogeneous covariant heat equation is
dominated by the flat torus heat kernel on every strictly positive source gap. -/
theorem norm_isCovHeatKernel_le_torusHeatKernel_of_skew
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsCovHeatKernel act T B p) {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    (hB : ∀ r ∈ Ioo s t, ContDiff ℝ 1 (B r ∘ torusProj)) (y x : Torus2) :
    ‖p s y t x‖ ≤ torusHeatKernel (t - s) (x - y) := by
  let K (z : Torus2) := p s z t x
  let k (z : Torus2) := torusHeatKernel (t - s) (x - z)
  have hlag : 0 < t - s := sub_pos.mpr hst
  apply norm_kernel_le_of_smooth_tests (K := K) (k := k) (fun _ => (torusHeatKernel_pos hlag _).le)
    (smooth_kernel_source_slice (show IsFundamentalSolOn _ _ _ from hp) hs hst ht x)
    (smooth_flat_kernel_source_slice hlag x) _ y
  intro χ hχ _ z
  let φ (w : Torus2) := χ w • z
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ torusProj) := hχ.smul_const z
  obtain ⟨u, hu, hu₀, huRep⟩ := hp.2 s ⟨hs, hst.trans_le ht⟩ φ hφ
  have hsub : IsClassicalSolOn (fun r => covLap act (B r)) (Icc s t) u :=
    ⟨hu.1.mono (fun _ hq => ⟨Icc_subset_Icc_right ht hq.1, hq.2⟩),
      fun r hr => hu.2 r (interior_mono (Icc_subset_Icc_right ht) hr)⟩
  obtain ⟨U, _, hU, hClassical⟩ := kernel_bundle_classical hst.le hsub
  have hc := norm_le_flatHeatEvolution_of_isClassicalSolOn_covLap act hskew hst.le hB hClassical x
  let nrm : C(E, ℝ) := ⟨fun v => ‖v‖, continuous_norm⟩
  change ‖U t x‖ ≤ flatHeatEvolution (Real.toNNReal (t - s)) (nrm.comp (U s)) x at hc
  rw [congrFun (hU t ⟨hst.le, le_rfl⟩) x, huRep t ⟨hst, ht⟩ x,
    flatHeatEvolution_apply_pos_kernel_sub (by rwa [Real.coe_toNNReal _ hlag.le]),
    Real.coe_toNNReal _ hlag.le] at hc
  have hnorm (w : Torus2) : nrm.comp (U s) w = ‖φ w‖ := by
    change ‖U s w‖ = _
    rw [congrFun (hU s ⟨le_rfl, hst.le⟩) w, hu₀]
  simpa only [K, k, φ, hnorm, smul_eq_mul] using hc

open scoped NNReal in
/-- Flat heat preserves pointwise comparison between continuous real data. -/
theorem pointwise_flatHeat_mono (d : ℝ≥0) {f g : C(Torus2, ℝ)}
    (h : ∀ y, f y ≤ g y) (x : Torus2) :
    flatHeatEvolution d f x ≤ flatHeatEvolution d g x := by
  by_cases hd : d = 0
  · simpa only [hd, flatHeatEvolution_zero, ContinuousLinearMap.id_apply] using h x
  have hpos : (0 : ℝ) < d := by exact_mod_cast pos_iff_ne_zero.mpr hd
  rw [flatHeatEvolution_apply_pos hpos, flatHeatEvolution_apply_pos hpos]
  have hK := continuous_torusHeatKernel hpos
  have hi (v : C(Torus2, ℝ)) : Integrable (fun y => torusHeatKernel d y • v (x - y)) :=
    (hK.smul (v.continuous.comp (continuous_const.sub continuous_id)))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  exact integral_mono (hi f) (hi g) fun y =>
    mul_le_mul_of_nonneg_left (h (x - y)) (torusHeatKernel_pos hpos y).le

private theorem flatHeat_delay_add {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (f : C(Torus2, ℝ)) :
    flatHeatEvolution (Real.toNNReal (c - b)) (flatHeatEvolution (Real.toNNReal (b - a)) f) =
      flatHeatEvolution (Real.toNNReal (c - a)) f := by
  have heq : Real.toNNReal (c - b) + Real.toNNReal (b - a) = Real.toNNReal (c - a) := by
    apply Subtype.ext
    change (↑(Real.toNNReal (c - b) + Real.toNNReal (b - a)) : ℝ) =
      (↑(Real.toNNReal (c - a)) : ℝ)
    simp only [NNReal.coe_add, Real.coe_toNNReal _ (sub_nonneg.mpr hab),
      Real.coe_toNNReal _ (sub_nonneg.mpr hbc),
      Real.coe_toNNReal _ (sub_nonneg.mpr (hab.trans hbc))]
    ring
  rw [← flatHeatEvolution_add, heq]

/-- Exact pointwise flat heat domination with the exponential of the time integral
of the spatial supremum of the potential's operator norm. -/
theorem norm_le_flatHeatEvolution_mul_exp_of_potential
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {s t : ℝ} (hst : s ≤ t) {B : ℝ → Torus2 → OneFormVal 𝔨}
    {u : ℝ → C(Torus2, E)} {R : ℝ → C(Torus2, E →L[ℝ] E)}
    (hB : ∀ r ∈ Ioo s t, ContDiff ℝ 1 (B r ∘ torusProj))
    (hu : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
      (Icc s t ×ˢ univ))
    (hR : ContinuousOn R (Icc s t))
    (hheat : ∀ r ∈ Ioo s t, ∀ y,
      HasDerivAt (fun q => u q y) (covLap act (B r) (u r) y + R r y (u r y)) r)
    (x : Torus2) :
    let nrm : C(E, ℝ) := ⟨fun v => ‖v‖, continuous_norm⟩
    ‖u t x‖ ≤ flatHeatEvolution (Real.toNNReal (t - s)) (nrm.comp (u s)) x *
      Real.exp (∫ r in s..t, ‖R r‖) := by
  let nrm : C(E, ℝ) := ⟨fun v => ‖v‖, continuous_norm⟩
  let Uabs (r : ℝ) := nrm.comp (u r)
  have hcU : Continuous (fun q : Icc s t × Torus2 => u q.1 q.2) :=
    continuous_torusLift_slab (f := fun r y => u r y) hu.continuousOn
  have hU : ContinuousOn u (Icc s t) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (⟨_, hcU⟩ : C(Icc s t × Torus2, E)).curry.continuous
  have hcR : Continuous (fun q : Icc s t × Torus2 => R q.1 q.2) := by
    have heval : Continuous (fun p : C(Torus2, E →L[ℝ] E) × Torus2 => p.1 p.2) :=
      continuous_eval
    have hRR : Continuous (fun r : Icc s t => R r) :=
      continuousOn_iff_continuous_domRestrict.mp hR
    exact heval.comp ((hRR.comp continuous_fst).prodMk continuous_snd)
  let GSlab : C(Icc s t, C(Torus2, E)) :=
    (⟨fun q => R q.1 q.2 (u q.1 q.2), hcR.clm_apply hcU⟩ : C(Icc s t × Torus2, E)).curry
  let G := IccExtend hst GSlab
  have hG : Continuous G := GSlab.continuous.Icc_extend'
  have hGval {r : ℝ} (hr : r ∈ Icc s t) (y : Torus2) : G r y = R r y (u r y) := by
    rw [show G = IccExtend hst GSlab from rfl, IccExtend_of_mem _ _ hr]
    rfl
  let Gabs (r : ℝ) := nrm.comp (G r)
  have hcAbs : ContinuousOn Uabs (Icc s t) := nrm.continuous_postcomp.comp_continuousOn hU
  have hcGabs : Continuous Gabs := nrm.continuous_postcomp.comp hG
  let F (r : ℝ) := flatHeatEvolution (Real.toNNReal (t - r)) (Uabs r) x
  let M := flatHeatEvolution (Real.toNNReal (t - s)) (Uabs s) x
  let α (r : ℝ) := ‖R r‖
  have hF : ContinuousOn F (Icc s t) :=
    (ContinuousMap.evalCLM ℝ x).continuous.comp_continuousOn
      (continuousOn_flatHeatEvolution_delay hcAbs t)
  have hα : ContinuousOn α (Icc s t) := hR.norm
  have hV (r : ℝ) (hr : r ∈ Icc s t) :
      F r ≤ M + ∫ q in s..r, α q * F q := by
    let J := ∫ q in s..r, flatHeatEvolution (Real.toNNReal (r - q)) (Gabs q)
    have hjI : IntervalIntegrable (fun q => flatHeatEvolution (Real.toNNReal (r - q)) (Gabs q))
        volume s r := intervalIntegrable_flatHeatEvolution_delay hcGabs.continuousOn
    have hUle (y : Torus2) : Uabs r y ≤
        (flatHeatEvolution (Real.toNNReal (r - s)) (Uabs s) + J) y := by
      have hsub : ContDiffOn ℝ 2 (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
          (Icc s r ×ˢ univ) := hu.mono (fun _ hz => ⟨Icc_subset_Icc_right hr.2 hz.1, hz.2⟩)
      have h := norm_le_flatHeatEvolution_add_of_skew act hskew (t := r) hr.1
        (fun q hq => hB q ⟨hq.1, hq.2.trans_le hr.2⟩) hsub hG.continuousOn
        (fun q hq z => by
          rw [hGval ⟨hq.1.le, (hq.2.trans_le hr.2).le⟩ z]
          exact hheat q ⟨hq.1, hq.2.trans_le hr.2⟩ z) y
      let ev : C(Torus2, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ y
      change ‖u r y‖ ≤ flatHeatEvolution (Real.toNNReal (r - s)) (Uabs s) y + ev J
      rw [show ev J = _ from (ev.intervalIntegral_comp_comm hjI).symm]
      exact h
    have hle := pointwise_flatHeat_mono (Real.toNNReal (t - r)) hUle x
    rw [map_add (flatHeatEvolution (E := ℝ) (Real.toNNReal (t - r))),
      ContinuousMap.add_apply, flatHeat_delay_add hr.1 hr.2] at hle
    let L : C(Torus2, ℝ) →L[ℝ] ℝ :=
      (ContinuousMap.evalCLM ℝ x).comp (flatHeatEvolution (Real.toNNReal (t - r)))
    change F r ≤ M + L J at hle
    rw [show L J = _ from (L.intervalIntegral_comp_comm hjI).symm] at hle
    apply hle.trans
    apply add_le_add_right
    refine intervalIntegral.integral_mono_on hr.1
      ((L.continuous.comp_continuousOn
        (continuousOn_flatHeatEvolution_delay hcGabs.continuousOn r)).intervalIntegrable_of_Icc
          (μ := volume) hr.1)
      (((hα.mul hF).mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1) ?_
    intro q hq
    have hqr : q ∈ Icc s t := Icc_subset_Icc_right hr.2 hq
    change flatHeatEvolution (Real.toNNReal (t - r))
      (flatHeatEvolution (Real.toNNReal (r - q)) (Gabs q)) x ≤ α q * F q
    rw [flatHeat_delay_add hq.2 hr.2]
    have hnorm (y : Torus2) : Gabs q y ≤ (α q • Uabs q) y := by
      change ‖G q y‖ ≤ ‖R q‖ * ‖u q y‖
      rw [hGval hqr y]
      exact ((R q y).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm _ _) (norm_nonneg _))
    have hg := pointwise_flatHeat_mono (Real.toNNReal (t - q)) hnorm x
    simpa only [map_smul, ContinuousMap.smul_apply, smul_eq_mul, F] using hg
  have hshift : MapsTo (fun r : ℝ => r + s) (Icc 0 (t - s)) (Icc s t) := by
    intro r hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hshiftV (r : ℝ) (hr : r ∈ Icc 0 (t - s)) :
      F (r + s) ≤ M + ∫ q in 0..r, α (q + s) * F (q + s) := by
    rw [intervalIntegral.integral_comp_add_right (fun q => α q * F q) s, zero_add]
    exact hV _ (hshift hr)
  have hshiftC : ContinuousOn (fun r : ℝ => r + s) (Icc 0 (t - s)) :=
    (continuous_id.add continuous_const).continuousOn
  have hpos : 0 ≤ t - s := sub_nonneg.mpr hst
  have hGr := add_intervalIntegral_le_mul_exp_of_le_add_intervalIntegral hpos
    (α := fun r => α (r + s)) (g := fun r => F (r + s)) (fun r => norm_nonneg (R (r + s)))
    ((hα.comp hshiftC hshift).intervalIntegrable_of_Icc (μ := volume) hpos)
    (((hα.mul hF).comp hshiftC hshift).intervalIntegrable_of_Icc (μ := volume) hpos) hshiftV
  rw [intervalIntegral.integral_comp_add_right (fun q => α q * F q) s,
    intervalIntegral.integral_comp_add_right α s, zero_add, sub_add_cancel] at hGr
  have hfin := (hV t ⟨hst, le_rfl⟩).trans hGr
  have hFt : F t = ‖u t x‖ := by
    unfold F
    rw [sub_self, Real.toNNReal_zero, flatHeatEvolution_zero, ContinuousLinearMap.id_apply]
    rfl
  rw [hFt] at hfin
  exact hfin

/-- An operator kernel for a covariant heat equation with a continuous bounded
endomorphism potential obeys the fixed-gap bound with the exact operator-norm loss. -/
theorem norm_fundamentalSol_covLap_add_potential_le_torusHeatKernel
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨} {R : ℝ → C(Torus2, E →L[ℝ] E)}
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsFundamentalSolOn (fun r f x => covLap act (B r) f x + R r x (f x)) T p)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    (hB : ∀ r ∈ Ioo s t, ContDiff ℝ 1 (B r ∘ torusProj))
    (hR : ContinuousOn R (Icc s t)) (y x : Torus2) :
    ‖p s y t x‖ ≤ Real.exp (∫ r in s..t, ‖R r‖) * torusHeatKernel (t - s) (x - y) := by
  let K (z : Torus2) := p s z t x
  let loss := Real.exp (∫ r in s..t, ‖R r‖)
  let k (z : Torus2) := loss * torusHeatKernel (t - s) (x - z)
  have hlag : 0 < t - s := sub_pos.mpr hst
  have hLoss : 0 ≤ loss := (Real.exp_pos _).le
  refine norm_kernel_le_of_smooth_tests (K := K) (k := k)
    (fun _ => mul_nonneg hLoss (torusHeatKernel_pos hlag _).le)
    (smooth_kernel_source_slice hp hs hst ht x)
    (contDiff_const.mul (smooth_flat_kernel_source_slice hlag x)) ?_ y
  intro χ hχ _ z
  let φ (w : Torus2) := χ w • z
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ torusProj) := hχ.smul_const z
  obtain ⟨u, hu, hu₀, huRep⟩ := hp.2 s ⟨hs, hst.trans_le ht⟩ φ hφ
  have hsub : IsClassicalSolOn (fun r f x => covLap act (B r) f x + R r x (f x)) (Icc s t) u :=
    ⟨hu.1.mono (fun _ hq => ⟨Icc_subset_Icc_right ht hq.1, hq.2⟩),
      fun r hr => hu.2 r (interior_mono (Icc_subset_Icc_right ht) hr)⟩
  obtain ⟨U, _, hU, hClassical⟩ := kernel_bundle_classical hst.le hsub
  have hc := norm_le_flatHeatEvolution_mul_exp_of_potential act hskew hst.le hB
    (hClassical.1.of_le (by simp)) hR (fun r hr y => hClassical.2 r (by rwa [interior_Icc]) y) x
  let nrm : C(E, ℝ) := ⟨fun v => ‖v‖, continuous_norm⟩
  change ‖U t x‖ ≤ flatHeatEvolution (Real.toNNReal (t - s)) (nrm.comp (U s)) x * loss at hc
  rw [congrFun (hU t ⟨hst.le, le_rfl⟩) x, huRep t ⟨hst, ht⟩ x,
    flatHeatEvolution_apply_pos_kernel_sub (by rwa [Real.coe_toNNReal _ hlag.le]),
    Real.coe_toNNReal _ hlag.le] at hc
  have hnorm (w : Torus2) : nrm.comp (U s) w = ‖φ w‖ := by
    change ‖U s w‖ = _
    rw [congrFun (hU s ⟨le_rfl, hst.le⟩) w, hu₀]
  simp_rw [k, mul_assoc, integral_const_mul, mul_comm loss]
  simpa only [K, φ, hnorm, smul_eq_mul] using hc

end YangMillsGlobal.Proofs
