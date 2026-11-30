/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn

import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import YangMillsGlobal.Heat.CovariantSchauder
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantRemainder
import YangMillsGlobal.YMFlow.RoughBackgroundSmoothForcedEvolution

/-! # Scalar Duhamel principle on a rough-background slab

Internal helpers for #107 (§10, L12496–12507), giving the scalar analogue of
`covariantCurvature_variationOfConstants` and its zero-initial-data consequence. -/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal. Translating time by `a` in a classical solution also translates its operator
and pulls its time set back by `τ ↦ a + τ`. -/
theorem IsClassicalSolOn.comp_const_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ → (Torus2 → E) → Torus2 → E} {I : Set ℝ} {u : ℝ → Torus2 → E}
    (hu : IsClassicalSolOn L I u) (a : ℝ) :
    IsClassicalSolOn (fun τ => L (a + τ)) ((fun τ => a + τ) ⁻¹' I) (fun τ => u (a + τ)) := by
  refine ⟨hu.1.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contDiffOn
    (fun _ hz => ⟨hz.1, hz.2⟩), fun t ht x => ?_⟩
  let e : ℝ ≃ₜ ℝ := Homeomorph.addLeft a
  change t ∈ interior (e ⁻¹' I) at ht
  rw [← e.preimage_interior] at ht
  simpa only [Function.comp_def, one_smul] using
    (hu.2 (a + t) ht x).scomp t ((hasDerivAt_id t).const_add a)

/-- Internal (K1; L12522–12527 `le:uh_bound`, horizon `s − a ≤ 2` for the core `Lᵖ` lemma; and
L1453–1465 `kernel:def-kernels`). A fundamental solution on `0 < s < t ≤ T` is one on
`0 < s < t ≤ T'` for `T' ≤ T`. Route: the smoothness clause by `ContDiffOn.mono`
(`{0 < s < t ≤ T'} ⊆ {0 < s < t ≤ T}`); for `s ∈ (0, T')` the classical solution from the
`T`-clause, restricted to `Icc s T'` (`ContDiffOn.mono`, `interior_mono`), with the same
value and the same kernel formula on `Ioc s T' ⊆ Ioc s T`. Consumer: `uh_estimate_lem` (`qm` at
horizon `σ − a` → horizon `s − a` for `s ≤ σ`, so that
`exists_integral_norm_rpow_duhamel_isCovHeatKernelCurv_le` applies with `T = s − a ≤ 2` even
when `σ > a + 2`), and A1. -/
theorem IsFundamentalSolOn.mono_horizon {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : ℝ → (Torus2 → E) → Torus2 → E} {T T' : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hT : T' ≤ T) (hp : IsFundamentalSolOn L T p) :
    IsFundamentalSolOn L T' p := by
  refine ⟨hp.1.mono fun q hq => ⟨hq.1, hq.2.1, hq.2.2.trans hT⟩, fun s hs φs hφs => ?_⟩
  obtain ⟨φ, hφ, hφs, hφf⟩ := hp.2 s ⟨hs.1, hs.2.trans_le hT⟩ φs hφs
  have hsub : Icc s T' ⊆ Icc s T := Icc_subset_Icc_right hT
  exact ⟨φ, ⟨hφ.1.mono (prod_mono hsub Subset.rfl), fun t ht x =>
    hφ.2 t (interior_mono hsub ht) x⟩, hφs, fun t ht x =>
    hφf t ⟨ht.1, ht.2.trans hT⟩ x⟩

/-- Internal (K2; L1453–1465, time translation of a fundamental solution; used by A1 to restart
the Duhamel integral at an interior time `m = a + ε`). For `0 ≤ ε`, the kernel
`(s, y; t, x) ↦ p(ε + s, y; ε + t, x)` is the fundamental solution of `L(ε + ·)` on
`0 < s < t ≤ T − ε`. Route: smoothness by composition with the affine map
`(s, y, t, x) ↦ (ε + s, y, ε + t, x)` (it maps `{0 < s < t ≤ T − ε}` into `{0 < s < t ≤ T}`,
using `0 ≤ ε`); for `s ∈ (0, T − ε)` apply the `T`-clause at `ε + s ∈ (0, T)` and translate the
classical solution with `IsClassicalSolOn.comp_const_add` (preimage of `Icc (ε + s) T` under
`τ ↦ ε + τ` is `Icc s (T − ε)`). The form `ε + ·` matches `IsClassicalSolOn.comp_const_add`
and `IsYMFlowOn.comp_const_add`. No `ε < T` is needed: for `T ≤ ε` both clauses are vacuous
(empty smooth set, empty `Ioo 0 (T − ε)`), so the statement carries no unused hypothesis. -/
theorem IsFundamentalSolOn.comp_const_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : ℝ → (Torus2 → E) → Torus2 → E} {T ε : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hε : 0 ≤ ε)
    (hp : IsFundamentalSolOn L T p) :
    IsFundamentalSolOn (fun t => L (ε + t)) (T - ε) (fun s y t x => p (ε + s) y (ε + t) x) := by
  refine ⟨?_, fun s hs φs hφs => ?_⟩
  · have hA : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) =>
        ((ε + q.1, q.2.1, ε + q.2.2.1, q.2.2.2) : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ))) := by
      fun_prop
    exact hp.1.comp hA.contDiffOn fun q hq =>
      ⟨by simp only; linarith [hq.1], by simp only; linarith [hq.2.1],
        by simp only; linarith [hq.2.2]⟩
  · obtain ⟨φ, hφ, hφs, hφf⟩ := hp.2 (ε + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ φs hφs
    have h := hφ.comp_const_add ε
    have hpre : (fun τ => ε + τ) ⁻¹' Icc (ε + s) T = Icc s (T - ε) := by
      ext τ; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;>
        constructor <;> linarith [h.1, h.2]
    rw [hpre] at h
    exact ⟨fun τ => φ (ε + τ), h, hφs, fun t ht x =>
      hφf (ε + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x⟩

/-- Internal (K1, curvature-kernel form; L12522–12527, L1453–1465).
`IsFundamentalSolOn.mono_horizon` for `IsCovHeatKernelCurv` (definitional unfolding; spelled
out because the operator type `E` is not inferable through the `IsCovHeatKernelCurv` head).
Route: `IsFundamentalSolOn.mono_horizon`. Consumer: `uh_estimate_lem` (`qm` at horizon `s − a`). -/
theorem IsCovHeatKernelCurv.mono_horizon {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {T T' : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E} (hT : T' ≤ T)
    (hq : IsCovHeatKernelCurv S act T B q) : IsCovHeatKernelCurv S act T' B q := by
  exact IsFundamentalSolOn.mono_horizon hT hq

/-- Internal (K2, curvature-kernel form; L1453–1465). `IsFundamentalSolOn.comp_const_add` for
`IsCovHeatKernelCurv` (definitional unfolding; the translated operator is
`covLapCurv S act (B (ε + t))`). Route: `IsFundamentalSolOn.comp_const_add`. -/
theorem IsCovHeatKernelCurv.comp_const_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {T ε : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E} (hε : 0 ≤ ε)
    (hq : IsCovHeatKernelCurv S act T B q) :
    IsCovHeatKernelCurv S act (T - ε) (fun τ => B (ε + τ))
      (fun s y t x => q (ε + s) y (ε + t) x) := by
  exact IsFundamentalSolOn.comp_const_add hε hq

private theorem scalarDuhamel_shifted_background (S : YMHSetting n 𝔤 V) {a : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a (a + 2)) B) :
    IsYMFlowOn S (Icc 0 2) (fun τ => B (a + τ)) := by
  refine ⟨hB.1.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contDiffOn
    (fun _ hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩), ?_⟩
  intro t ht x
  rw [interior_Icc] at ht
  have ht' : a + t ∈ interior (Icc a (a + 2)) := by
    rw [interior_Icc]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  simpa only [Function.comp_def, one_smul] using
    (hB.2 (a + t) ht' x).scomp t ((hasDerivAt_id t).const_add a)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem scalarDuhamel_potential_smooth (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      covLapDivergencePotential act.toContinuousBilinearMap (B z.1) (torusProj z.2))
      (Icc a b ×ˢ univ) := by
  let a := act.toContinuousBilinearMap
  rw [contDiffOn_infty]
  intro k
  have hZ := contDiffOn_covLapZerothOrder_lift a hab (m := (k : ℕ∞ω))
    (by simpa only [Nat.cast_succ] using (contDiffOn_infty.mp hB) k.succ)
  have hD (j : Fin 2) := contDiffOn_torusPartial_lift
    (f := fun r => covLapFirstOrder a (B r) j) hab (m := (k : ℕ∞ω))
    (by simpa only [Nat.cast_succ] using (contDiffOn_infty.mp
      (contDiffOn_covLapFirstOrder_lift a hB j)) k.succ) j
  simpa only [covLapDivergencePotential, Fin.sum_univ_two] using hZ.sub ((hD 0).add (hD 1))

private theorem scalarDuhamel_operator_eq (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {r : ℝ} {u : Torus2 → E}
    (hB : ContDiff ℝ 1 (B r ∘ torusProj)) (hu : ContDiff ℝ 2 (u ∘ torusProj)) (x : Torus2) :
    torusDivergenceHeatOperator
      (fun j s => covLapFirstOrder act.toContinuousBilinearMap (B s) j)
      (fun s => covLapDivergencePotential act.toContinuousBilinearMap (B s)) r u x =
      covLap act (B r) u x := by
  have hAct : (ContinuousLinearMap.coeLM ℝ).comp
      act.toContinuousBilinearMap.toLinearMap = act := by
    ext X v
    exact act.toContinuousBilinearMap_apply X v
  let D (j : Fin 2) := covLapFirstOrder act.toContinuousBilinearMap (B r) j
  have hD (j : Fin 2) : ContDiff ℝ 1 (D j ∘ torusProj) := by
    let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
    exact ((act.toContinuousBilinearMap.comp P).contDiff.comp hB).const_smul _
  have h := covLap_eq_sum_torusPartial_divergence act.toContinuousBilinearMap hB hu x
  rw [hAct] at h
  unfold torusDivergenceHeatOperator covLapDivergencePotential
  change _ + ((∑ j, D j x (torusPartial j u x)) + _) = _
  rw [sum_clm_torusPartial_eq_sum_divergence hD (hu.of_le (by simp)), h,
    Finset.sum_sub_distrib]
  simp only [sub_add_cancel, sub_apply, sum_apply]
  abel

private theorem scalarDuhamel_kernel_continuous
    {L : ℝ → (Torus2 → E) → Torus2 → E} {b T : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsFundamentalSolOn L T p) (hb : b ≤ T) :
    Continuous (fun z : Ioo (0 : ℝ) b × Torus2 × Torus2 => p z.1 z.2.1 b z.2.2) := by
  apply (IsOpenQuotientMap.id.prodMap
    (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap)).continuous_comp_iff.mp
  exact hp.1.continuousOn.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_fst.comp continuous_snd).prodMk
        (continuous_const.prodMk (continuous_snd.comp continuous_snd))))
    (fun z => ⟨z.1.property.1, z.1.property.2, hb⟩)

private theorem scalarDuhamel_endpoint_eq_kernel (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {r b T : ℝ} (hr : 0 < r) (hrb : r < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    (g : C(Torus2, E)) (x : Torus2) :
    let D (j : Fin 2) (s : ℝ) := covLapFirstOrder act.toContinuousBilinearMap (B s) j
    let c (s : ℝ) := covLapDivergencePotential act.toContinuousBilinearMap (B s)
    let hBs := hB.1.mono (Set.prod_mono
      (show Icc r b ⊆ Ioc 0 T from fun _ hz => ⟨hr.trans_le hz.1, hz.2.trans hb⟩) Subset.rfl)
    liftedHeatEndpointCLM hrb D c
      (fun j => (contDiffOn_covLapFirstOrder_lift _ hBs j).of_le (by simp))
      ((scalarDuhamel_potential_smooth act hrb hBs).of_le (by simp)) g x =
      ∫ y, p r y b x (g y) := by
  intro D c hBs
  let hD (j : Fin 2) := contDiffOn_covLapFirstOrder_lift act.toContinuousBilinearMap hBs j
  let hc := scalarDuhamel_potential_smooth act hrb hBs
  let hD₁ (j : Fin 2) := (hD j).of_le (show (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
  let hc₁ := hc.of_le (show (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
  let P := liftedHeatEndpointCLM hrb D c hD₁ hc₁
  have hF : IsFundamentalSolOn (fun s => covLap act (B s)) T p := hp
  have hSmooth (f : C(Torus2, E)) (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj)) :
      P f x = ∫ y, p r y b x (f y) := by
    let w := liftedHeatPathCLM hrb D c hD₁ hc₁ f
    let W (s : ℝ) := IccExtend hrb.le w s
    have hw := isLiftedHeatSlabMild_liftedHeatPathCLM hrb D c hD₁ hc₁ f
    have hwC : IsClassicalSolOn (fun s => covLap act (B s)) (Icc r b) (fun s y => W s y) := by
      refine ⟨contDiffOn_infty_liftedDivergenceHeatSlabMild hrb D c hD hc f w hw hf, ?_⟩
      intro s hs y
      rw [interior_Icc] at hs
      obtain ⟨A, hA, hAy⟩ := exists_hasDerivAt_heatSlabMild hrb D c
        (fun j => (hD j).of_le (by simp)) (hc.of_le (by simp)) f w hw hs
      have hTime := (ContinuousMap.evalCLM ℝ y).hasFDerivAt.comp_hasDerivAt s hA
      have hWs : W s = w ⟨s, Ioo_subset_Icc_self hs⟩ :=
        IccExtend_of_mem hrb.le w (Ioo_subset_Icc_self hs)
      have hw₂ : ContDiff ℝ 2 (W s ∘ torusProj) := by
        rw [hWs]
        exact contDiff_two_of_heatSlabMild hrb D c (fun j => (hD j).of_le (by simp))
          (hc.of_le (by simp)) f w hw ⟨s, hs.1, hs.2.le⟩
      have hAy' : A y = covLap act (B s) (W s) y := by
        rw [← scalarDuhamel_operator_eq act
          ((contDiff_torusLift_slice hBs (Ioo_subset_Icc_self hs)).of_le (by simp)) hw₂ y, hWs]
        exact hAy y
      exact hTime.congr_deriv hAy'
    obtain ⟨v, hv, hv₀, hVert⟩ := hF.2 r ⟨hr, hrb.trans_le hb⟩ f hf
    have hvC : IsClassicalSolOn (fun s => covLap act (B s)) (Icc r b) v :=
      ⟨hv.1.mono (Set.prod_mono (Icc_subset_Icc_right hb) Subset.rfl),
        fun s hs => hv.2 s (interior_mono (Icc_subset_Icc_right hb) hs)⟩
    have hW₀ : W r = f := by
      change IccExtend hrb.le w r = f
      rw [IccExtend_of_mem hrb.le w ⟨le_rfl, hrb.le⟩]
      exact hw.initial
    have hU := eqOn_isClassicalSolOn_covLap act hskew hrb hBs hwC hvC
      (by rw [hW₀, hv₀]) ⟨hrb.le, le_rfl⟩
    have hWb : W b = P f := IccExtend_of_mem hrb.le w ⟨hrb.le, le_rfl⟩
    exact (congrArg (fun k : C(Torus2, E) => k x) hWb).symm.trans
      ((congrFun hU x).trans (hVert b ⟨hrb, hb⟩ x))
  have hHeat : Tendsto (fun d : ℝ => flatHeatOperator d g) (𝓝[>] 0) (𝓝 g) := by
    have h := (continuousOn_flatHeatOperator_apply g).continuousWithinAt
      (show (0 : ℝ) ∈ Ici 0 from le_rfl)
    rw [ContinuousWithinAt, flatHeatOperator_zero, ContinuousLinearMap.id_apply] at h
    exact h.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  let Q (f : C(Torus2, E)) := ∫ y, p r y b x (f y)
  have hQ (f : C(Torus2, E)) :=
    integrable_and_norm_integral_covHeatKernel_apply_le S act hskew
      hB hp hr hrb hb f x
  have hDist (f : C(Torus2, E)) : dist (Q f) (Q g) ≤ dist f g := by
    rw [dist_eq_norm, dist_eq_norm]
    have h := (hQ (f - g)).2
    simpa only [ContinuousMap.sub_apply, map_sub, integral_sub (hQ f).1 (hQ g).1, Q] using h
  have hQt : ContinuousAt Q g := Metric.continuousAt_iff.mpr fun ε hε =>
    ⟨ε, hε, fun f h => (hDist f).trans_lt h⟩
  have hPt := (((ContinuousMap.evalCLM ℝ x).continuous.comp P.continuous).continuousAt
    (x := g)).tendsto.comp hHeat
  have hNear : (fun d : ℝ => P (flatHeatOperator d g) x) =ᶠ[𝓝[>] 0]
      fun d => Q (flatHeatOperator d g) := by
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact hSmooth _ (contDiff_flatHeatOperator_apply (show 0 < d from hd) g)
  exact tendsto_nhds_unique_of_eventuallyEq hPt (hQt.tendsto.comp hHeat) hNear

private theorem scalarDuhamel_hasDerivAt_slices
    {a b : ℝ} (hab : a < b) {v : ℝ → Torus2 → E}
    (hv : ContDiffOn ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) => v z.1 (torusProj z.2))
      (Icc a b ×ˢ univ)) :
    ∃ u : ℝ → C(Torus2, E), Continuous u ∧
      (∀ r ∈ Icc a b, (u r : Torus2 → E) = v r) ∧
      ∀ r ∈ Ioo a b, ∃ A : C(Torus2, E),
        HasDerivAt u A r ∧ ∀ x, A x = deriv (fun s => v s x) r := by
  let U : C(Icc a b × Torus2, E) := ⟨_, continuous_torusLift_slab hv.continuousOn⟩
  let u := IccExtend hab.le U.curry
  have hu : Continuous u := U.curry.continuous.Icc_extend'
  have huval (r : ℝ) (hr : r ∈ Icc a b) : (u r : Torus2 → E) = v r := by
    rw [show u r = IccExtend hab.le U.curry r from rfl, IccExtend_of_mem _ _ hr]
    rfl
  let d (r : ℝ) (x : Torus2) := derivWithin (fun s => v s x) (Icc a b) r
  have hdC : Continuous (fun z : Icc a b × Torus2 => d z.1 z.2) := by
    apply continuous_torusLift_slab (f := d)
    let W := Icc a b ×ˢ (univ : Set (Fin 2 → ℝ))
    have hW : UniqueDiffOn ℝ W := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
    refine ((ContinuousLinearMap.apply ℝ E (1, 0)).continuous.comp_continuousOn
      (hv.continuousOn_fderivWithin hW (by simp))).congr ?_
    rintro ⟨s, y⟩ hs
    have hline : HasDerivAt (fun t : ℝ => (t, y)) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
    have hMap : MapsTo (fun t : ℝ => (t, y)) (Icc a b) W :=
      fun _ hz => ⟨hz, mem_univ _⟩
    have hcomp := (hv.differentiableOn (by simp) _ hs).hasFDerivWithinAt
      |>.comp_hasDerivWithinAt s hline.hasDerivWithinAt hMap
    exact hcomp.derivWithin (uniqueDiffOn_Icc hab s hs.1)
  let A₀ : C(Icc a b × Torus2, E) := ⟨_, hdC⟩
  let A := IccExtend hab.le A₀.curry
  have hA : Continuous A := A₀.curry.continuous.Icc_extend'
  have hAval (s : ℝ) (hs : s ∈ Ioo a b) (x : Torus2) :
      A s x = deriv (fun t => v t x) s := by
    rw [show A s = IccExtend hab.le A₀.curry s from rfl,
      IccExtend_of_mem _ _ (Ioo_subset_Icc_self hs)]
    exact derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
  refine ⟨u, hu, huval, fun r hr => ⟨A r, ?_, hAval r hr⟩⟩
  have hPrim := intervalIntegral.integral_hasDerivAt_right (hA.intervalIntegrable a r)
    hA.aestronglyMeasurable.stronglyMeasurableAtFilter hA.continuousAt
  refine (hPrim.const_add (u a)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
  ext x
  let ev : C(Torus2, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ x
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le
    (ev.continuous.comp hu).continuousOn (f' := fun s => ev (A s)) (fun s hs => by
      have hs' : s ∈ Ioo a b := ⟨hs.1, hs.2.trans ht.2⟩
      change HasDerivAt (fun q => u q x) (A s x) s
      rw [hAval s hs' x]
      obtain ⟨y, rfl⟩ := torusProj_surjective x
      have hMap : MapsTo (fun t : ℝ => (t, y)) (Icc a b)
          (Icc a b ×ˢ (univ : Set (Fin 2 → ℝ))) := fun _ hz => ⟨hz, mem_univ _⟩
      have hd := (hv.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        hMap).differentiableOn (by simp) s (Ioo_subset_Icc_self hs')
      exact ((hd.differentiableAt (Icc_mem_nhds hs'.1 hs'.2)).hasDerivAt).congr_of_eventuallyEq
        (by filter_upwards [Icc_mem_nhds hs'.1 hs'.2] with q hq; exact congrFun (huval q hq) _))
    ((ev.continuous.comp hA).intervalIntegrable a t)
  rw [ev.intervalIntegral_comp_comm (hA.intervalIntegrable a t)] at hFTC
  change ev (∫ s in a..t, A s) = u t x - u a x at hFTC
  change u t x = u a x + ev (∫ s in a..t, A s)
  rw [hFTC]
  abel

private theorem scalarDuhamel_forcing_path
    {L : ℝ → (Torus2 → E) → Torus2 → E} {b T : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsFundamentalSolOn L T p) (hb : b ≤ T)
    (G : ℝ → C(Torus2, E)) (hG : Continuous G) :
    ∃ K : ℝ → C(Torus2, E), ContinuousOn K (Ioo 0 b) ∧
      ∀ r ∈ Ioo 0 b, ∀ x, K r x = ∫ y, p r y b x (G r y) := by
  let J (z : Ioo (0 : ℝ) b × Torus2) (y : Torus2) := p z.1 y b z.2 (G z.1 y)
  have hJ : Continuous (fun z : (Ioo (0 : ℝ) b × Torus2) × Torus2 => J z.1 z.2) := by
    have hK := scalarDuhamel_kernel_continuous hp hb
    have hMap : Continuous (fun z : (Ioo (0 : ℝ) b × Torus2) × Torus2 =>
        (z.1.1, z.2, z.1.2)) :=
      (continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
    exact (hK.comp hMap).clm_apply (continuous_eval.comp
      ((hG.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
        continuous_snd))
  let : LocallyCompactSpace (Ioo (0 : ℝ) b) := isOpen_Ioo.locallyCompactSpace
  have hI : Continuous (fun z : Ioo (0 : ℝ) b × Torus2 => ∫ y, J z y) := by
    simpa only [setIntegral_univ] using
      continuous_parametric_integral_of_continuous (μ := (volume : Measure Torus2))
        (f := J) hJ isCompact_univ
  let A : C(Ioo (0 : ℝ) b × Torus2, E) := ⟨_, hI⟩
  let K (r : ℝ) : C(Torus2, E) := if hr : r ∈ Ioo 0 b then A.curry ⟨r, hr⟩ else 0
  refine ⟨K, ?_, fun r hr x => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    apply A.curry.continuous.congr
    intro r
    change A.curry r = K r
    rw [show K r = A.curry r from dite_eq_left r.property]
  · rw [show K r = A.curry ⟨r, hr⟩ from dite_eq_left hr]
    rfl

private theorem scalarDuhamel_positive_window (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {r b T : ℝ} (hr : 0 < r) (hrb : r < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    (u G K : ℝ → C(Torus2, E)) (hu : ContinuousOn u (Icc r b)) (hG : ContinuousOn G (Icc r b))
    (hu₂ : ∀ s ∈ Ioo r b, ContDiff ℝ 2 (u s ∘ torusProj))
    (hEq : ∀ s ∈ Ioo r b, ∃ A : C(Torus2, E),
      HasDerivAt u (A + G s) s ∧ ∀ x, A x = covLap act (B s) (u s) x)
    (hKI : IntervalIntegrable K volume r b)
    (hK : ∀ s ∈ Ioo 0 b, ∀ x, K s x = ∫ y, p s y b x (G s y)) (x : Torus2) :
    u b x = (∫ y, p r y b x (u r y)) + (∫ s in r..b, K s) x := by
  let D (j : Fin 2) (s : ℝ) := covLapFirstOrder act.toContinuousBilinearMap (B s) j
  let c (s : ℝ) := covLapDivergencePotential act.toContinuousBilinearMap (B s)
  have hBs := hB.1.mono (Set.prod_mono
    (show Icc r b ⊆ Ioc 0 T from fun _ hz => ⟨hr.trans_le hz.1, hz.2.trans hb⟩) Subset.rfl)
  let hD (j : Fin 2) :=
    (contDiffOn_covLapFirstOrder_lift act.toContinuousBilinearMap hBs j).of_le
    (show (3 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
  let hc := (scalarDuhamel_potential_smooth act hrb hBs).of_le
    (show (2 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
  let P := liftedHeatEndpointCLM hrb D c
    (fun j => (hD j).of_le (by norm_num)) (hc.of_le (by norm_num))
  have hForce (s : ℝ) (hs : s ∈ Ioo r b) : ∃ A : C(Torus2, E),
      HasDerivAt u (A + G s) s ∧ ∀ x, A x = torusDivergenceHeatOperator D c s (u s) x := by
    obtain ⟨A, hA, hAx⟩ := hEq s hs
    refine ⟨A, hA, fun x => (hAx x).trans ?_⟩
    exact (scalarDuhamel_operator_eq act
      ((contDiff_torusLift_slice hBs (Ioo_subset_Icc_self hs)).of_le (by simp)) (hu₂ s hs) x).symm
  let w := u b - (P (u r) + ∫ s in r..b, K s)
  let L : C(Torus2, E) →ₗ[ℝ] ℝ :=
    { toFun := fun z => torusInnerPairing z w
      map_add' := fun v z => by
        simp only [torusInnerPairing, ContinuousMap.add_apply, inner_add_left]
        exact integral_add
          ((v.continuous.inner w.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
          ((z.continuous.inner w.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
      map_smul' := fun k z => by
        simp only [torusInnerPairing, ContinuousMap.smul_apply, real_inner_smul_left,
          integral_const_mul, smul_eq_mul, RingHom.id_apply] }
  have hL (z : C(Torus2, E)) : ‖L z‖ ≤ (‖w‖ * volume.real (univ : Set Torus2)) * ‖z‖ := by
    have hBound (x : Torus2) : ‖inner ℝ (z x) (w x)‖ ≤ ‖z‖ * ‖w‖ := by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm (z x) (w x)).trans
        (mul_le_mul (z.norm_coe_le_norm x) (w.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _))
    exact (norm_integral_le_of_norm_le_const (Eventually.of_forall hBound)).trans_eq (by ring)
  let M := L.mkContinuous _ hL
  have hPair : M (u b) - M (P (u r)) = M (∫ s in r..b, K s) := by
    rw [← M.intervalIntegral_comp_comm hKI]
    have h := integral_torusInnerPairing_forced_forward_eq_sub
      hrb D c hD hc u G hu hG hu₂ hForce w
    change torusInnerPairing (u b) w - torusInnerPairing (P (u r)) w = _
    rw [h]
    apply intervalIntegral.integral_congr_Ioo_of_le hrb.le
    intro s hs
    dsimp only
    rw [dite_eq_left hs]
    congr 1
    ext x
    exact (scalarDuhamel_endpoint_eq_kernel S act hskew (hr.trans hs.1) hs.2 hb hB hp (G s) x).trans
      (hK s ⟨hr.trans hs.1, hs.2⟩ x).symm
  have hw : torusInnerPairing w w = 0 := by
    change M w = 0
    simp only [w, map_sub, map_add]
    linarith only [hPair]
  have hC : Continuous (fun y => inner ℝ (w y) (w y)) := w.continuous.inner w.continuous
  have hi := hC.integrable_of_hasCompactSupport (μ := volume) (.of_compactSpace _)
  have hAe := (integral_eq_zero_iff_of_nonneg (fun _ : Torus2 => real_inner_self_nonneg) hi).mp hw
  have hZero := (hC.ae_eq_iff_eq volume continuous_zero).mp hAe
  have hU : u b = P (u r) + ∫ s in r..b, K s :=
    sub_eq_zero.mp (ContinuousMap.ext fun y => inner_self_eq_zero.mp (congrFun hZero y) : w = 0)
  have hP : P (u r) x = ∫ y, p r y b x (u r y) :=
    scalarDuhamel_endpoint_eq_kernel S act hskew hr hrb hb hB hp (u r) x
  rw [hU, ContinuousMap.add_apply, hP]

/-- Internal (L12496–12499, `e:vh_duhamel`, scalar Duhamel representation; Q4). A classical
solution `v` of `∂_t v = Δ_B v + f` on `[a, a + 2]` with `v(a) = 0` and `f` continuous on the
closed slab is `v(t, x) = ∫_a^t ∫ 𝔭_B(s, y; t, x) f(s, y)` for `t ∈ (a, a + 2]`. In the source
`v = curl_B u_h`, `f = curl_B h − 2 ad(∇_B^2 F^{12}) u^2 − 2 ad(∇_B^1 F^{12}) u^1` (the
classical-solution input is `lemma:curl-equation`, #97). Route: copy
`covariantCurvature_variationOfConstants` (`YMFlow/RoughBackgroundCovariantRemainder.lean`) on
`[r, t]`, `r > a`, for the translated flow: the generic pairing identity
`integral_torusInnerPairing_forced_forward_eq_sub` (drift and potential of `covLap` via
`covLap_eq_sum_torusPartial_divergence`) plus a scalar analogue of the private
`curvedSlabEndpoint_apply_eq_kernel`, with the sup bound from
`integrable_and_norm_integral_covHeatKernel_apply_le`; then `r ↓ a` with `‖v(r)‖_∞ → 0`, as in
`covariantCurvature_eq_duhamel_of_zero_initial_limit`. (A route through the backward equation
of `p` would need the terminal delta limit `∫ p(s, ·; t, x) v(s) → v(t, x)` as `s ↑ t`, which
is not on main.) About 300 lines. -/
theorem eq_duhamel_isCovHeatKernel_bracket_shift_of_isClassicalSolOn (S : YMHSetting n 𝔤 V)
    {a : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a (a + 2)) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
    (hp : IsCovHeatKernel S.bracket 2 (fun τ => B (a + τ)) p)
    {f : ℝ → Torus2 → 𝔤}
    (hf : ContinuousOn (fun z : ℝ × Torus2 => f z.1 z.2) (Icc a (a + 2) ×ˢ univ))
    {v : ℝ → Torus2 → 𝔤}
    (hv : IsClassicalSolOn (fun r φ y => covLap S.bracket (B r) φ y + f r y) (Icc a (a + 2)) v)
    (hv₀ : ∀ x, v a x = 0) :
    ∀ t ∈ Ioc a (a + 2), ∀ x, v t x = ∫ s in a..t, ∫ y, p (s - a) y (t - a) x (f s y) := by
  intro t ht x
  let b := t - a
  have hb : 0 < b := sub_pos.mpr ht.1
  have hb₂ : b ≤ 2 := by dsimp [b]; linarith [ht.2]
  have hShift : MapsTo (fun r : ℝ => a + r) (Icc 0 b) (Icc a (a + 2)) :=
    fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hB₂ := scalarDuhamel_shifted_background S hB
  have hB' : IsYMFlowOn S (Ioc 0 2) (fun r => B (a + r)) :=
    ⟨hB₂.1.mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl),
      fun r hr => hB₂.2 r (interior_mono Ioc_subset_Icc_self hr)⟩
  have hv' : IsClassicalSolOn (fun r φ y => covLap S.bracket (B (a + r)) φ y + f (a + r) y)
      (Icc 0 b) (fun r => v (a + r)) := by
    have h := hv.comp_const_add a
    exact ⟨h.1.mono (Set.prod_mono hShift Subset.rfl),
      fun r hr => h.2 r (interior_mono hShift hr)⟩
  obtain ⟨u, hu, huval, huDer⟩ := scalarDuhamel_hasDerivAt_slices (v := fun r => v (a + r)) hb
    (hv'.1.of_le (show (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp))
  have hF : Continuous (fun z : Icc 0 b × Torus2 => f (a + z.1) z.2) :=
    hf.comp_continuous
      (((continuous_const.add continuous_subtype_val).comp continuous_fst).prodMk continuous_snd)
      (fun z => ⟨hShift z.1.property, mem_univ _⟩)
  let F : C(Icc 0 b × Torus2, 𝔤) := ⟨_, hF⟩
  let G := IccExtend hb.le F.curry
  have hG : Continuous G := F.curry.continuous.Icc_extend'
  have hGval (r : ℝ) (hr : r ∈ Icc 0 b) (y : Torus2) : G r y = f (a + r) y := by
    rw [show G r = IccExtend hb.le F.curry r from rfl, IccExtend_of_mem _ _ hr]
    rfl
  have hu₂ (r : ℝ) (hr : r ∈ Ioo 0 b) : ContDiff ℝ 2 (u r ∘ torusProj) := by
    rw [huval r (Ioo_subset_Icc_self hr)]
    exact (contDiff_torusLift_slice (f := fun s => v (a + s)) hv'.1
      (Ioo_subset_Icc_self hr)).of_le (by simp)
  have hEq (r : ℝ) (hr : r ∈ Ioo 0 b) : ∃ A : C(Torus2, 𝔤),
      HasDerivAt u (A + G r) r ∧ ∀ y, A y = covLap S.bracket (B (a + r)) (u r) y := by
    obtain ⟨A, hA, hAy⟩ := huDer r hr
    refine ⟨A - G r, by simpa only [sub_add_cancel] using hA, fun y => ?_⟩
    rw [ContinuousMap.sub_apply, hAy y, (hv'.2 r (by rwa [interior_Icc]) y).deriv,
      hGval _ (Ioo_subset_Icc_self hr), add_sub_cancel_right, huval _ (Ioo_subset_Icc_self hr)]
  obtain ⟨K, hKc, hK⟩ := scalarDuhamel_forcing_path
    (show IsFundamentalSolOn (fun r => covLap S.bracket (B (a + r))) 2 p from hp) hb₂ G hG
  have hNorm (r : ℝ) (hr : r ∈ Ioo 0 b) (g : C(Torus2, 𝔤)) (y : Torus2) :
      ‖∫ z, p r z b y (g z)‖ ≤ ‖g‖ :=
    (integrable_and_norm_integral_covHeatKernel_apply_le S S.bracket S.inner_bracket_left
      hB' hp hr.1 hr.2 hb₂ g y).2
  have hKI : IntervalIntegrable K volume 0 b := by
    have hDom := hG.norm.continuousOn.intervalIntegrable_of_Icc (μ := volume) hb.le
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le] at hDom ⊢
    apply hDom.mono' (hKc.aestronglyMeasurable measurableSet_Ioo)
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun r hr => ?_)
    exact (ContinuousMap.norm_le_of_nonempty (K r)).mpr fun y =>
      (congrArg norm (hK r hr y)).trans_le (hNorm r hr (G r) y)
  have hNear : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 b := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)] with r h₀ h₁
    exact ⟨h₀, h₁⟩
  have hu₀ : u 0 = 0 := by
    ext y
    simpa only [huval 0 ⟨le_rfl, hb.le⟩, add_zero, ContinuousMap.zero_apply] using hv₀ y
  have hZero : Tendsto (fun r => ∫ y, p r y b x (u r y)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun r => ‖u r‖) (hNear.mono fun r hr => hNorm r hr (u r) x) ?_
    simpa only [hu₀, norm_zero] using
      (hu.norm.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hPrim : ContinuousOn (fun r => ∫ s in r..b, K s) (Icc 0 b) := by
    rw [← uIcc_of_le hb.le]
    apply intervalIntegral.continuousOn_primitive_interval_left
    rw [uIcc_of_le hb.le, IntegrableOn, ← restrict_Ioc_eq_restrict_Icc]
    exact hKI.1
  let ev : C(Torus2, 𝔤) →L[ℝ] 𝔤 := ContinuousMap.evalCLM ℝ x
  have hLim := ev.continuous.continuousAt.tendsto.comp
    ((hPrim 0 ⟨le_rfl, hb.le⟩).mono_left
      (le_inf nhdsWithin_le_nhds
        (le_principal_iff.mpr (hNear.mono fun _ hr => Ioo_subset_Icc_self hr))))
  have hSum := hZero.add hLim
  rw [zero_add] at hSum
  have hMatch : (fun _ : ℝ => u b x) =ᶠ[𝓝[>] (0 : ℝ)]
      fun r => (∫ y, p r y b x (u r y)) + ev (∫ s in r..b, K s) := by
    filter_upwards [hNear] with r hr
    exact scalarDuhamel_positive_window S S.bracket S.inner_bracket_left hr.1 hr.2 hb₂ hB' hp u G K
      hu.continuousOn hG.continuousOn (fun s hs => hu₂ s ⟨hr.1.trans hs.1, hs.2⟩)
      (fun s hs => hEq s ⟨hr.1.trans hs.1, hs.2⟩) (hKI.mono_set (by
        rw [uIcc_of_le hr.2.le, uIcc_of_le hb.le]
        exact Icc_subset_Icc_left hr.1.le)) hK x
  have hEnd : u b x = ev (∫ s in 0..b, K s) :=
    tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hSum hMatch
  have ht' : a + b = t := by dsimp [b]; ring
  rw [show v t x = u b x by rw [huval b ⟨hb.le, le_rfl⟩, ht'], hEnd,
    ← ev.intervalIntegral_comp_comm hKI]
  calc
    _ = ∫ r in 0..b, ∫ y, p r y b x (f (a + r) y) :=
      intervalIntegral.integral_congr_Ioo_of_le hb.le fun r hr => by
        change K r x = _
        simp only [hK r hr, hGval r (Ioo_subset_Icc_self hr)]
    _ = _ := by
      simpa only [add_sub_cancel_left, add_zero, ht'] using
        intervalIntegral.integral_comp_add_left
          (fun s => ∫ y, p (s - a) y b x (f s y)) (a := 0) (b := b) a

/-- Internal (L12501–12507, scalar Duhamel principle for the `curl_B h` part, forward
direction; Q4). For the bracket kernel `p` of `B(a + ·)` and `f` smooth on the closed slab,
`w(t, x) = ∫_a^t ∫ 𝔭_B(s, y; t, x) f(s, y)` is a classical solution of `∂_t w = Δ_B w + f` on
`[a, a + 2]`. Needed for the `curl_B h` part of `e:vh_duhamel` (input `hu` of
`exists_norm_sq_integral_isCovHeatKernel_curl_forcing_le`, with `f = curl_B h`). Route as for
the curvature kernel: a scalar wrapper of `exists_smooth_forcedDivergenceHeatSlab_zero` (drift and
potential of `covLap`), then the scalar representation lemma
`eq_duhamel_isCovHeatKernel_bracket_shift_of_isClassicalSolOn` above. The translated solution
`IsClassicalSolOn.comp_const_add` then feeds the `hu` input of that curl-forcing bound. -/
theorem isClassicalSolOn_duhamel_isCovHeatKernel_bracket_shift (S : YMHSetting n 𝔤 V) {a : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a (a + 2)) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
    (hp : IsCovHeatKernel S.bracket 2 (fun τ => B (a + τ)) p)
    {f : ℝ → Torus2 → 𝔤}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2))
      (Icc a (a + 2) ×ˢ univ)) :
    IsClassicalSolOn (fun r φ y => covLap S.bracket (B r) φ y + f r y) (Icc a (a + 2))
      (fun t x => ∫ s in a..t, ∫ y, p (s - a) y (t - a) x (f s y)) := by
  have ha : a < a + 2 := by linarith
  obtain ⟨w, A, hw, hw₀, _, hA⟩ := exists_smooth_forcedDivergenceHeatSlab_zero ha
    (fun j r => covLapFirstOrder S.bracket.toContinuousBilinearMap (B r) j)
    (fun r => covLapDivergencePotential S.bracket.toContinuousBilinearMap (B r)) f
    (contDiffOn_covLapFirstOrder_lift _ hB.1) (scalarDuhamel_potential_smooth S.bracket ha hB.1) hf
  have hwC : IsClassicalSolOn (fun r φ y => covLap S.bracket (B r) φ y + f r y) (Icc a (a + 2))
      (fun r y => w r y) := by
    refine ⟨hw, fun r hr x => ?_⟩
    have hr' : r ∈ Ioo a (a + 2) := by simpa only [interior_Icc] using hr
    have hrI : r ∈ Icc a (a + 2) := Ioo_subset_Icc_self hr'
    have hDer := (hA r hrI).1.hasDerivAt (Icc_mem_nhds hr'.1 hr'.2)
    have hEval := (ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt r hDer
    apply hEval.congr_deriv
    change A r x = covLap S.bracket (B r) (w r) x + f r x
    rw [(hA r hrI).2, scalarDuhamel_operator_eq S.bracket
      ((contDiff_torusLift_slice hB.1 hrI).of_le (by simp))
      ((contDiff_torusLift_slice (f := fun s y => w s y) hw hrI).of_le (by simp))]
  have hf' : ContinuousOn (fun z : ℝ × Torus2 => f z.1 z.2) (Icc a (a + 2) ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_torusLift_slab hf.continuousOn).comp
      (((continuous_fst.comp continuous_subtype_val).subtype_mk (fun z => z.property.1)).prodMk
        (continuous_snd.comp continuous_subtype_val))
  have heq := eq_duhamel_isCovHeatKernel_bracket_shift_of_isClassicalSolOn S hB hp hf' hwC
    (fun x => by rw [hw₀, ContinuousMap.zero_apply])
  have hOn (r : ℝ) (hr : r ∈ Icc a (a + 2)) (x : Torus2) :
      (∫ s in a..r, ∫ y, p (s - a) y (r - a) x (f s y)) = w r x := by
    rcases hr.1.eq_or_lt with he | he
    · subst r
      simp [hw₀]
    · exact (heq r ⟨he, hr.2⟩ x).symm
  refine ⟨hw.congr (fun z hz => hOn z.1 hz.1 (torusProj z.2)), fun r hr x => ?_⟩
  have hr' : r ∈ Ioo a (a + 2) := by simpa only [interior_Icc] using hr
  change HasDerivAt (fun t => ∫ s in a..t, ∫ y, p (s - a) y (t - a) x (f s y))
    (covLap S.bracket (B r) (fun y => ∫ s in a..r, ∫ z, p (s - a) z (r - a) y (f s z)) x +
      f r x) r
  rw [show (fun y => ∫ s in a..r, ∫ z, p (s - a) z (r - a) y (f s z)) = w r from
    funext (hOn r (Ioo_subset_Icc_self hr'))]
  exact (hwC.2 r hr x).congr_of_eventuallyEq
    (by filter_upwards [Icc_mem_nhds hr'.1 hr'.2] with s hs; exact hOn s hs x)

/-- Internal (L12496–12499, `e:vh_duhamel`, splitting the forcing). For `f` continuous on the
closed slab, each slice `y ↦ 𝔭_B(s, y; t, x) f(s, y)` is integrable for `s ∈ (a, t)` and
`s ↦ ∫ 𝔭_B(s, y; t, x) f(s, y) dy` is interval integrable on `[a, t]`. Extracted from the
proof of `eq_duhamel_isCovHeatKernel_bracket_shift_of_isClassicalSolOn`. -/
theorem integrable_intervalIntegrable_isCovHeatKernel_bracket_shift (S : YMHSetting n 𝔤 V)
    {a : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a (a + 2)) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
    (hp : IsCovHeatKernel S.bracket 2 (fun τ => B (a + τ)) p)
    {f : ℝ → Torus2 → 𝔤}
    (hf : ContinuousOn (fun z : ℝ × Torus2 => f z.1 z.2) (Icc a (a + 2) ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ioc a (a + 2)) (x : Torus2) :
    (∀ s ∈ Ioo a t, Integrable (fun y => p (s - a) y (t - a) x (f s y))) ∧
      IntervalIntegrable (fun s => ∫ y, p (s - a) y (t - a) x (f s y)) volume a t := by
  have hb : 0 < t - a := sub_pos.mpr ht.1
  have hb₂ : t - a ≤ 2 := by linarith [ht.2]
  have hShift : MapsTo (fun r : ℝ => a + r) (Icc 0 (t - a)) (Icc a (a + 2)) :=
    fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hB₂ := scalarDuhamel_shifted_background S hB
  have hB' : IsYMFlowOn S (Ioc 0 2) (fun r => B (a + r)) :=
    ⟨hB₂.1.mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl),
      fun r hr => hB₂.2 r (interior_mono Ioc_subset_Icc_self hr)⟩
  refine ⟨fun s hs => ?_, ?_⟩
  · have hsI : s ∈ Icc a (a + 2) := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    let g : C(Torus2, 𝔤) := ⟨f s, hf.comp_continuous (continuous_const.prodMk continuous_id)
      (fun y => ⟨hsI, mem_univ y⟩)⟩
    exact (integrable_and_norm_integral_covHeatKernel_apply_le S S.bracket S.inner_bracket_left
      hB' hp (sub_pos.mpr hs.1) (sub_lt_sub_right hs.2 a) hb₂ g x).1
  have hF : Continuous (fun z : Icc 0 (t - a) × Torus2 => f (a + z.1) z.2) :=
    hf.comp_continuous
      (((continuous_const.add continuous_subtype_val).comp continuous_fst).prodMk continuous_snd)
      (fun z => ⟨hShift z.1.property, mem_univ _⟩)
  let F : C(Icc 0 (t - a) × Torus2, 𝔤) := ⟨_, hF⟩
  let G := IccExtend hb.le F.curry
  have hG : Continuous G := F.curry.continuous.Icc_extend'
  have hGval (r : ℝ) (hr : r ∈ Icc 0 (t - a)) (y : Torus2) : G r y = f (a + r) y := by
    rw [show G r = IccExtend hb.le F.curry r from rfl, IccExtend_of_mem _ _ hr]
    rfl
  obtain ⟨K, hKc, hK⟩ := scalarDuhamel_forcing_path
    (show IsFundamentalSolOn (fun r => covLap S.bracket (B (a + r))) 2 p from hp) hb₂ G hG
  have hShifted : IntervalIntegrable (fun r => ∫ y, p r y (t - a) x (f (a + r) y))
      volume 0 (t - a) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le]
    refine IntegrableOn.congr_fun (f := fun r => K r x) ?_ (fun r hr => by
      simp only [hK r hr x, hGval r (Ioo_subset_Icc_self hr)]) measurableSet_Ioo
    have hDom := hG.norm.continuousOn.intervalIntegrable_of_Icc (μ := volume) hb.le
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le] at hDom
    refine hDom.mono' (((ContinuousMap.evalCLM ℝ x).continuous.comp_continuousOn hKc)
      |>.aestronglyMeasurable measurableSet_Ioo) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun r hr => ?_)
    exact (congrArg norm (hK r hr x)).trans_le
      ((integrable_and_norm_integral_covHeatKernel_apply_le S S.bracket S.inner_bracket_left
        hB' hp hr.1 hr.2 hb₂ (G r) x).2)
  simpa only [zero_add, add_sub_cancel, sub_add_cancel] using hShifted.comp_sub_right a

/-! ## General horizon (#107) -/

private theorem scalarDuhamel_shifted_background_Ioc (S : YMHSetting n 𝔤 V) {a b : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc a b) B) :
    IsYMFlowOn S (Ioc 0 (b - a)) (fun τ => B (a + τ)) := by
  let e : ℝ ≃ₜ ℝ := Homeomorph.addLeft a
  have hpre : e ⁻¹' Ioc a b = Ioc 0 (b - a) := by
    ext t
    change (a + t ∈ Ioc a b) ↔ t ∈ Ioc 0 (b - a)
    simp only [mem_Ioc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  refine ⟨hB.1.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contDiffOn
    (fun z hz => ⟨?_, hz.2⟩), fun t ht x => ?_⟩
  · change z.1 ∈ e ⁻¹' Ioc a b
    rw [hpre]
    exact hz.1
  · rw [← hpre, ← e.preimage_interior] at ht
    simpa only [Function.comp_def, one_smul] using
      (hB.2 (a + t) ht x).scomp t ((hasDerivAt_id t).const_add a)

private theorem scalarDuhamel_forcing_path_on_Icc (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T r b : ℝ} (hr : 0 ≤ r) (hrb : r < b) (hbT : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    {f : ℝ → Torus2 → E}
    (hf : ContinuousOn (fun z : ℝ × Torus2 => f z.1 z.2) (Icc r b ×ˢ univ)) :
    ∃ G K : ℝ → C(Torus2, E), Continuous G ∧
      (∀ s ∈ Icc r b, ∀ y, G s y = f s y) ∧ IntervalIntegrable K volume r b ∧
      ∀ s ∈ Ioo 0 b, ∀ x, K s x = ∫ y, p s y b x (G s y) := by
  let F : C(Icc r b × Torus2, E) := ⟨_, hf.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    (fun z => ⟨z.1.property, mem_univ _⟩)⟩
  let G := IccExtend hrb.le F.curry
  have hG : Continuous G := F.curry.continuous.Icc_extend'
  obtain ⟨K, hKc, hK⟩ := scalarDuhamel_forcing_path
    (show IsFundamentalSolOn (fun s => covLap act (B s)) T p from hp) hbT G hG
  refine ⟨G, K, hG, fun s hs y => ?_, ?_, hK⟩
  · rw [show G s = IccExtend hrb.le F.curry s from rfl, IccExtend_of_mem _ _ hs]
    rfl
  · have hDom := hG.norm.continuousOn.intervalIntegrable_of_Icc (μ := volume) hrb.le
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hrb.le] at hDom ⊢
    have hsub : Ioo r b ⊆ Ioo 0 b := Ioo_subset_Ioo_left hr
    apply hDom.mono' ((hKc.mono hsub).aestronglyMeasurable measurableSet_Ioo)
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun s hs => ?_)
    have hs' := hsub hs
    exact (ContinuousMap.norm_le_of_nonempty (K s)).mpr fun x =>
      (congrArg norm (hK s hs' x)).trans_le
        (integrable_and_norm_integral_covHeatKernel_apply_le S act hskew
          hB hp hs'.1 hs'.2 hbT (G s) x).2

/-- Positive-time variation of constants for a forced classical solution with a skew action. -/
theorem eq_integral_isCovHeatKernel_add_duhamel_of_isClassicalSolOn_act
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    {r b : ℝ} (hr : 0 < r) (hrb : r < b) (hbT : b ≤ T) {f : ℝ → Torus2 → E}
    (hf : ContinuousOn (fun z : ℝ × Torus2 => f z.1 z.2) (Icc r b ×ˢ univ))
    {v : ℝ → Torus2 → E}
    (hv : IsClassicalSolOn (fun s φ y => covLap act (B s) φ y + f s y) (Icc r b) v)
    (x : Torus2) :
    v b x = (∫ z, p r z b x (v r z)) + ∫ s in r..b, ∫ y, p s y b x (f s y) := by
  obtain ⟨u, hu, huval, huDer⟩ := scalarDuhamel_hasDerivAt_slices hrb
    (hv.1.of_le (show (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp))
  obtain ⟨G, K, hG, hGval, hKI, hK⟩ :=
    scalarDuhamel_forcing_path_on_Icc S act hskew hr.le hrb hbT hB hp hf
  have hu₂ (s : ℝ) (hs : s ∈ Ioo r b) : ContDiff ℝ 2 (u s ∘ torusProj) := by
    rw [huval s (Ioo_subset_Icc_self hs)]
    exact (contDiff_torusLift_slice hv.1 (Ioo_subset_Icc_self hs)).of_le (by simp)
  have hEq (s : ℝ) (hs : s ∈ Ioo r b) : ∃ A : C(Torus2, E),
      HasDerivAt u (A + G s) s ∧ ∀ y, A y = covLap act (B s) (u s) y := by
    obtain ⟨A, hA, hAy⟩ := huDer s hs
    refine ⟨A - G s, by simpa only [sub_add_cancel] using hA, fun y => ?_⟩
    rw [ContinuousMap.sub_apply, hAy y, (hv.2 s (by rwa [interior_Icc]) y).deriv,
      hGval _ (Ioo_subset_Icc_self hs), add_sub_cancel_right, huval _ (Ioo_subset_Icc_self hs)]
  let ev : C(Torus2, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ x
  have hRep := scalarDuhamel_positive_window S act hskew hr hrb hbT hB hp u G K
    hu.continuousOn hG.continuousOn hu₂ hEq hKI hK x
  change u b x = (∫ y, p r y b x (u r y)) + ev (∫ s in r..b, K s) at hRep
  rw [← ev.intervalIntegral_comp_comm hKI, huval b ⟨hrb.le, le_rfl⟩,
    huval r ⟨le_rfl, hrb.le⟩] at hRep
  rw [hRep]
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le hrb.le
  intro s hs
  change K s x = _
  simp only [hK s ⟨hr.trans hs.1, hs.2⟩ x, hGval s (Ioo_subset_Icc_self hs)]

/-- Internal (L8764–8772). Use `scalarDuhamel_forcing_path_on_Icc` and
`scalarDuhamel_positive_window` in `RoughBackgroundScalarDuhamel`; evaluate the
continuous-map valued time integral at the terminal spatial point. -/
theorem eq_integral_isCovHeatKernel_add_duhamel_of_hasDerivAt
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    {f : ℝ → Torus2 → E} (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (u : ℝ → C(Torus2, E)) (hu : ContinuousOn u (Icc a b))
    (hu₂ : ∀ s ∈ Ioo a b, ContDiff ℝ 2 (u s ∘ torusProj))
    (huEq : ∀ s ∈ Ioo a b, ∃ v : C(Torus2, E), HasDerivAt u v s ∧
      ∀ x, v x = covLap act (B s) (u s) x + f s x) (x : Torus2) :
    u b x = (∫ y, p a y b x (u a y)) + ∫ s in a..b, ∫ y, p s y b x (f s y) := by
  obtain ⟨G, K, hG, hGval, hKI, hK⟩ :=
    scalarDuhamel_forcing_path_on_Icc S act hSkew ha.le hab hb hB hp (f := f) hf
  have hEq (s : ℝ) (hs : s ∈ Ioo a b) : ∃ A : C(Torus2, E),
      HasDerivAt u (A + G s) s ∧ ∀ y, A y = covLap act (B s) (u s) y := by
    obtain ⟨v, hv, hvEq⟩ := huEq s hs
    refine ⟨v - G s, by simpa only [sub_add_cancel] using hv, fun y => ?_⟩
    rw [ContinuousMap.sub_apply, hvEq y, hGval s (Ioo_subset_Icc_self hs), add_sub_cancel_right]
  let ev : C(Torus2, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ x
  have hRep := scalarDuhamel_positive_window S act hSkew ha hab hb hB hp u G K
    hu hG.continuousOn hu₂ hEq hKI hK x
  change u b x = (∫ y, p a y b x (u a y)) + ev (∫ s in a..b, K s) at hRep
  rw [← ev.intervalIntegral_comp_comm hKI] at hRep
  rw [hRep]
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le hab.le
  intro s hs
  change K s x = _
  simp only [hK s ⟨ha.trans hs.1, hs.2⟩ x, hGval s (Ioo_subset_Icc_self hs)]

/-- Internal (S0; L12496–12499 and L12577–12600, the scalar variation of constants from an interior
source time). For a flow on `(0, T]` (singular at `0` allowed), its bracket kernel `p`,
`0 < r < b ≤ T`, `f` continuous on `[r, b] × 𝕋²` and `v` a classical solution of
`∂_s v = Δ_B v + f` on `[r, b]`:
`v(b, x) = ∫ p(r, z; b, x) v(r, z) dz + ∫_r^b ∫ p(s, y; b, x) f(s, y)`. Route: a public wrapper
of the private `scalarDuhamel_positive_window` (this file), which is already this identity for
a general `T` and a flow on `Ioc 0 T`; its inputs are built as in the proof of
`eq_duhamel_isCovHeatKernel_bracket_shift_of_isClassicalSolOn`
(`scalarDuhamel_hasDerivAt_slices` and `scalarDuhamel_forcing_path` on `[r, b]`, `IccExtend`
of `f`), about 60 lines. D5's proof need not change; it may become the `b = a + 2` corollary
of S2. -/
theorem eq_integral_isCovHeatKernel_add_duhamel_of_isClassicalSolOn (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤} (hp : IsCovHeatKernel S.bracket T B p)
    {r b : ℝ} (hr : 0 < r) (hrb : r < b) (hbT : b ≤ T) {f : ℝ → Torus2 → 𝔤}
    (hf : ContinuousOn (fun z : ℝ × Torus2 => f z.1 z.2) (Icc r b ×ˢ univ))
    {v : ℝ → Torus2 → 𝔤}
    (hv : IsClassicalSolOn (fun s φ y => covLap S.bracket (B s) φ y + f s y) (Icc r b) v)
    (x : Torus2) :
    v b x = (∫ z, p r z b x (v r z)) + ∫ s in r..b, ∫ y, p s y b x (f s y) :=
  eq_integral_isCovHeatKernel_add_duhamel_of_isClassicalSolOn_act
    S S.bracket S.inner_bracket_left hB hp hr hrb hbT hf hv x

/-- Internal (H4; L12496–12499, splitting the forcing, general horizon). The statement of
`integrable_intervalIntegrable_isCovHeatKernel_bracket_shift` with the kernel horizon `b − a` and,
deliberately stronger, the flow only on `(a, b]`: the implemented proof uses only
`IsYMFlowOn S (Ioc 0 2) (B(a + ·))` (its `hB'`) and `f` on the closed slab, through the sup bound
`integrable_and_norm_integral_covHeatKernel_apply_le`. Route: that proof with `2` replaced by
`b − a`. The horizon-2 statement becomes its corollary (`hB.mono Ioc_subset_Icc_self`). -/
theorem integrable_intervalIntegrable_isCovHeatKernel_bracket_horizon (S : YMHSetting n 𝔤 V)
    {a b : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc a b) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
    (hp : IsCovHeatKernel S.bracket (b - a) (fun τ => B (a + τ)) p)
    {f : ℝ → Torus2 → 𝔤}
    (hf : ContinuousOn (fun z : ℝ × Torus2 => f z.1 z.2) (Icc a b ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ioc a b) (x : Torus2) :
    (∀ s ∈ Ioo a t, Integrable (fun y => p (s - a) y (t - a) x (f s y))) ∧
      IntervalIntegrable (fun s => ∫ y, p (s - a) y (t - a) x (f s y)) volume a t := by
  have hd : 0 < t - a := sub_pos.mpr ht.1
  have hdT : t - a ≤ b - a := sub_le_sub_right ht.2 a
  have hB' := scalarDuhamel_shifted_background_Ioc S hB
  have hf' : ContinuousOn (fun z : ℝ × Torus2 => f (a + z.1) z.2)
      (Icc 0 (t - a) ×ˢ univ) :=
    hf.comp ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn
      (fun z hz => ⟨by
        change a + z.1 ∈ Icc a b
        exact ⟨by linarith [hz.1.1], by linarith [hz.1.2, ht.2]⟩, hz.2⟩)
  obtain ⟨G, K, _, hGval, hKI, hK⟩ :=
    scalarDuhamel_forcing_path_on_Icc S S.bracket S.inner_bracket_left le_rfl hd hdT hB' hp (f :=
      fun r => f (a + r)) hf'
  refine ⟨fun s hs => ?_, ?_⟩
  · have hs' : s - a ∈ Ioo 0 (t - a) := ⟨sub_pos.mpr hs.1, sub_lt_sub_right hs.2 a⟩
    have hi := (integrable_and_norm_integral_covHeatKernel_apply_le S S.bracket S.inner_bracket_left
      hB' hp hs'.1 hs'.2 hdT (G (s - a)) x).1
    simpa only [hGval (s - a) (Ioo_subset_Icc_self hs'), add_sub_cancel] using hi
  have hShifted : IntervalIntegrable (fun r => ∫ y, p r y (t - a) x (f (a + r) y))
      volume 0 (t - a) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hd.le] at ⊢ hKI
    refine IntegrableOn.congr_fun (f := fun r => K r x) ?_ (fun r hr => by
      simp only [hK r hr x, hGval r (Ioo_subset_Icc_self hr)]) measurableSet_Ioo
    exact (ContinuousMap.evalCLM ℝ x).integrable_comp hKI
  simpa only [zero_add, add_sub_cancel, sub_add_cancel] using hShifted.comp_sub_right a

private theorem scalarDuhamel_eventually_mem_positive_window {b : ℝ} (hb : 0 < b) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo 0 b := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)] with r h₀ h₁
  exact ⟨h₀, h₁⟩

omit [FiniteDimensional ℝ 𝔤] in
private theorem scalarDuhamel_tendsto_integral_left {b : ℝ} (hb : 0 < b) {F : ℝ → 𝔤}
    (hF : IntervalIntegrable F volume 0 b) :
    Tendsto (fun r => ∫ s in r..b, F s) (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..b, F s)) := by
  have hPrim : ContinuousOn (fun r => ∫ s in r..b, F s) (Icc 0 b) := by
    rw [← uIcc_of_le hb.le]
    apply intervalIntegral.continuousOn_primitive_interval_left
    rw [uIcc_of_le hb.le, IntegrableOn, ← restrict_Ioc_eq_restrict_Icc]
    exact hF.1
  exact (hPrim 0 ⟨le_rfl, hb.le⟩).mono_left
    (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      ((scalarDuhamel_eventually_mem_positive_window hb).mono fun _ hr => Ioo_subset_Icc_self hr)))

/-- Internal (S1; L12577–12600 closed-face scalar Duhamel principle with non-zero datum, generic
horizon; `e:vh_mod_last_term`). For a Yang–Mills flow on `[0, T]`, its bracket kernel `p`, `f`
continuous on the closed slab, `v` a classical solution of `∂_r v = Δ_B v + f` on `[0, T]`,
`0 < b ≤ T` and `P` the source slice of `p` at `(b, x)`:
`v(b, x) = ∫ P(z) v(0, z) dz + ∫_0^b ∫ p(r, y; b, x) f(r, y)`. Statement unchanged from
revision 2; it is a new name, D5 is not changed by it. Route: S0 on `[r, b]`, then
`r ↓ 0`: dominated convergence for `∫ p(r, z; b, x) v(r, z)` (bound
`Proofs.norm_isCovHeatKernel_le_torusHeatKernel_of_skew`, `v` continuous on the closed slab, `hP`)
and the integrability of H4 (`integrable_intervalIntegrable_isCovHeatKernel_bracket_horizon`) for
the Duhamel term. Also serves §11 closed-source propagation across a jump. -/
theorem eq_integral_sourceSlice_add_duhamel_isCovHeatKernel_of_isClassicalSolOn
    (S : YMHSetting n 𝔤 V) {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤} (hp : IsCovHeatKernel S.bracket T B p)
    {f : ℝ → Torus2 → 𝔤}
    (hf : ContinuousOn (fun z : ℝ × Torus2 => f z.1 z.2) (Icc 0 T ×ˢ univ))
    {v : ℝ → Torus2 → 𝔤}
    (hv : IsClassicalSolOn (fun r φ y => covLap S.bracket (B r) φ y + f r y) (Icc 0 T) v)
    {b : ℝ} (hb : 0 < b) (hbT : b ≤ T) (x : Torus2) {P : Torus2 → 𝔤 →L[ℝ] 𝔤}
    (hP : ∀ z, Tendsto (fun r => p r z b x) (𝓝[>] 0) (𝓝 (P z))) :
    v b x = (∫ z, P z (v 0 z)) + ∫ r in (0 : ℝ)..b, ∫ y, p r y b x (f r y) := by
  have hB' : IsYMFlowOn S (Ioc 0 T) B :=
    ⟨hB.1.mono (prod_mono Ioc_subset_Icc_self Subset.rfl),
      fun r hr => hB.2 r (interior_mono Ioc_subset_Icc_self hr)⟩
  have hInt : IntervalIntegrable (fun r => ∫ y, p r y b x (f r y)) volume 0 b := by
    simpa only [sub_zero] using
      (integrable_intervalIntegrable_isCovHeatKernel_bracket_horizon S hB'
        (by simpa only [sub_zero, zero_add] using hp) hf ⟨hb, hbT⟩ x).2
  have hV := continuous_torusLift_slab hv.1.continuousOn
  obtain ⟨M, _, hM⟩ := exists_bound_torusLift_slab hv.1.continuousOn
  obtain ⟨D, _, hD⟩ := exists_bound_torusLift_slab
    (contDiffOn_torusHeatKernel_lift.continuousOn.mono
      (prod_mono (fun _ hd => (half_pos hb).trans_le hd.1) Subset.rfl :
        Icc (b / 2) b ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioi 0 ×ˢ univ))
  have hData : Tendsto (fun r => ∫ z, p r z b x (v r z)) (𝓝[>] 0)
      (𝓝 (∫ z, P z (v 0 z))) := by
    have hNear := scalarDuhamel_eventually_mem_positive_window (half_pos hb)
    have hHalf : b / 2 < b := half_lt_self hb
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => D * M)
      ?_ ?_ (integrable_const _) ?_
    · filter_upwards [hNear] with r hr
      have hrb := hr.2.trans hHalf
      have hRow := (scalarDuhamel_kernel_continuous
        (show IsFundamentalSolOn (fun s => covLap S.bracket (B s)) T p from hp) hbT).comp
          (continuous_const.prodMk (continuous_id.prodMk continuous_const) :
            Continuous (fun z : Torus2 => ((⟨r, hr.1, hrb⟩ : Ioo 0 b), z, x)))
      have hVr := hV.comp (continuous_const.prodMk continuous_id :
        Continuous (fun z : Torus2 => ((⟨r, hr.1.le, hrb.le.trans hbT⟩ : Icc 0 T), z)))
      exact (hRow.clm_apply hVr).aestronglyMeasurable
    · filter_upwards [hNear] with r hr
      have hrb := hr.2.trans hHalf
      have hSmooth (s : ℝ) (hs : s ∈ Ioo r b) : ContDiff ℝ 1 (B s ∘ torusProj) :=
        (contDiff_torusLift_slice hB.1 ⟨(hr.1.trans hs.1).le, hs.2.le.trans hbT⟩).of_le (by simp)
      refine ae_of_all _ fun z => ((p r z b x).le_opNorm (v r z)).trans ?_
      have hBound := Proofs.norm_isCovHeatKernel_le_torusHeatKernel_of_skew S.bracket
        S.inner_bracket_left hp hr.1 hrb hbT hSmooth z x
      have hKernel : ‖p r z b x‖ ≤ D := hBound.trans ((le_abs_self _).trans
        (hD (b - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩ (x - z)))
      exact mul_le_mul hKernel (hM r ⟨hr.1.le, hrb.le.trans hbT⟩ z) (norm_nonneg _)
        ((norm_nonneg _).trans hKernel)
    · refine ae_of_all _ fun z => ?_
      have hVz : ContinuousOn (fun r => v r z) (Icc 0 T) := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact hV.comp (continuous_id.prodMk continuous_const)
      have hVlim := (hVz 0 ⟨le_rfl, hb.le.trans hbT⟩).mono_left
        (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
          (hNear.mono fun r hr => ⟨hr.1.le, (hr.2.trans hHalf).le.trans hbT⟩)))
      have happly : Continuous (fun q : (𝔤 →L[ℝ] 𝔤) × 𝔤 => q.1 q.2) :=
        continuous_fst.clm_apply continuous_snd
      exact (happly.tendsto _).comp ((hP z).prodMk_nhds hVlim)
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
    (hData.add (scalarDuhamel_tendsto_integral_left hb hInt)) ?_
  filter_upwards [scalarDuhamel_eventually_mem_positive_window hb] with r hr
  have hsub : Icc r b ⊆ Icc 0 T := fun _ hs => ⟨hr.1.le.trans hs.1, hs.2.trans hbT⟩
  exact eq_integral_isCovHeatKernel_add_duhamel_of_isClassicalSolOn S hB' hp hr.1 hr.2 hbT
    (hf.mono (prod_mono hsub Subset.rfl))
    ⟨hv.1.mono (prod_mono hsub Subset.rfl), fun s hs => hv.2 s (interior_mono hsub hs)⟩ x

/-- Internal (S2; L12496–12499, `e:vh_duhamel`, scalar Duhamel representation on a general
horizon). The statement of D5 `eq_duhamel_isCovHeatKernel_bracket_shift_of_isClassicalSolOn` with
the flow on `[a, b]` and the kernel horizon `b − a` in place of `[a, a + 2]` and `2`. Route: S0 for
`B(a + ·)` (on `Ioc 0 (b − a)`) at `r ∈ (0, t − a)`, then `r ↓ 0`:
`‖∫ p(r, z; t − a, x) v(a + r, z)‖ ≤ ‖v(a + r)‖_∞ → 0`
(`integrable_and_norm_integral_covHeatKernel_apply_le`, `v` continuous on the closed slab,
`hv₀`), and the Duhamel term converges by H4. D5 becomes the `b = a + 2` corollary
(statement unchanged). If `b ≤ a` the conclusion is vacuous. -/
theorem eq_duhamel_isCovHeatKernel_bracket_horizon_of_isClassicalSolOn (S : YMHSetting n 𝔤 V)
    {a b : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a b) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
    (hp : IsCovHeatKernel S.bracket (b - a) (fun τ => B (a + τ)) p)
    {f : ℝ → Torus2 → 𝔤}
    (hf : ContinuousOn (fun z : ℝ × Torus2 => f z.1 z.2) (Icc a b ×ˢ univ))
    {v : ℝ → Torus2 → 𝔤}
    (hv : IsClassicalSolOn (fun r φ y => covLap S.bracket (B r) φ y + f r y) (Icc a b) v)
    (hv₀ : ∀ x, v a x = 0) :
    ∀ t ∈ Ioc a b, ∀ x, v t x = ∫ s in a..t, ∫ y, p (s - a) y (t - a) x (f s y) := by
  intro t ht x
  let d := t - a
  have hd : 0 < d := sub_pos.mpr ht.1
  have hdT : d ≤ b - a := sub_le_sub_right ht.2 a
  have hShift : MapsTo (fun r : ℝ => a + r) (Icc 0 d) (Icc a b) :=
    fun r hr => ⟨by linarith [hr.1], by dsimp [d] at hr; linarith [hr.2, ht.2]⟩
  have hB₁ : IsYMFlowOn S (Ioc a b) B :=
    ⟨hB.1.mono (prod_mono Ioc_subset_Icc_self Subset.rfl),
      fun r hr => hB.2 r (interior_mono Ioc_subset_Icc_self hr)⟩
  have hB' := scalarDuhamel_shifted_background_Ioc S hB₁
  have hv' : IsClassicalSolOn (fun r φ y => covLap S.bracket (B (a + r)) φ y + f (a + r) y)
      (Icc 0 d) (fun r => v (a + r)) := by
    have h := hv.comp_const_add a
    exact ⟨h.1.mono (prod_mono hShift Subset.rfl),
      fun r hr => h.2 r (interior_mono hShift hr)⟩
  have hf' : ContinuousOn (fun z : ℝ × Torus2 => f (a + z.1) z.2) (Icc 0 d ×ˢ univ) :=
    hf.comp ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn
      (fun _ hz => ⟨hShift hz.1, hz.2⟩)
  let U : C(Icc (0 : ℝ) d × Torus2, 𝔤) :=
    ⟨_, continuous_torusLift_slab (f := fun r => v (a + r)) hv'.1.continuousOn⟩
  let u := IccExtend hd.le U.curry
  have hu : Continuous u := U.curry.continuous.Icc_extend'
  have huval (r : ℝ) (hr : r ∈ Icc 0 d) (y : Torus2) : u r y = v (a + r) y := by
    rw [show u r = IccExtend hd.le U.curry r from rfl, IccExtend_of_mem _ _ hr]
    rfl
  have hu₀ : u 0 = 0 := by
    ext y
    simpa only [huval 0 ⟨le_rfl, hd.le⟩, add_zero, ContinuousMap.zero_apply] using hv₀ y
  have hNear := scalarDuhamel_eventually_mem_positive_window hd
  have hData : Tendsto (fun r => ∫ y, p r y d x (v (a + r) y)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun r => ‖u r‖) (hNear.mono fun r hr => ?_) ?_
    · simp_rw [← huval r (Ioo_subset_Icc_self hr)]
      exact (integrable_and_norm_integral_covHeatKernel_apply_le S S.bracket S.inner_bracket_left
        hB' hp hr.1 hr.2 hdT (u r) x).2
    · simpa only [hu₀, norm_zero] using
        (hu.norm.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hInt : IntervalIntegrable (fun r => ∫ y, p r y d x (f (a + r) y)) volume 0 d := by
    have h := (integrable_intervalIntegrable_isCovHeatKernel_bracket_horizon S hB₁ hp hf ht x).2
    simpa only [d, add_sub_cancel_left, sub_self] using h.comp_add_left a
  have hLim := hData.add (scalarDuhamel_tendsto_integral_left hd hInt)
  rw [zero_add] at hLim
  have hEnd : v (a + d) x = ∫ r in (0 : ℝ)..d, ∫ y, p r y d x (f (a + r) y) := by
    refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hLim ?_
    filter_upwards [hNear] with r hr
    have hsub : Icc r d ⊆ Icc 0 d := Icc_subset_Icc_left hr.1.le
    exact eq_integral_isCovHeatKernel_add_duhamel_of_isClassicalSolOn S hB' hp hr.1 hr.2 hdT
      (hf'.mono (prod_mono hsub Subset.rfl))
      ⟨hv'.1.mono (prod_mono hsub Subset.rfl), fun s hs => hv'.2 s (interior_mono hsub hs)⟩ x
  have ht' : a + d = t := by dsimp [d]; ring
  rw [ht'] at hEnd
  rw [hEnd]
  simpa only [add_sub_cancel_left, add_zero, ht'] using
    intervalIntegral.integral_comp_add_left
      (fun s => ∫ y, p (s - a) y d x (f s y)) (a := 0) (b := d) a

/-- Internal (H3; L12501–12507, scalar Duhamel principle for the `curl_B h` part on a general
horizon). The statement of `isClassicalSolOn_duhamel_isCovHeatKernel_bracket_shift` with the flow
on `[a, b]` and the kernel horizon `b − a`. Route: its proof with `a + 2` replaced by `b`
(`exists_smooth_forcedDivergenceHeatSlab_zero` and `scalarDuhamel_potential_smooth` take any
`a < b`; S2 in place of D5); the case `b ≤ a` is trivial (the slab is at most one slice, on which
the integral is `0`). The horizon-2 statement becomes its corollary (unchanged). -/
theorem isClassicalSolOn_duhamel_isCovHeatKernel_bracket_horizon (S : YMHSetting n 𝔤 V)
    {a b : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a b) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
    (hp : IsCovHeatKernel S.bracket (b - a) (fun τ => B (a + τ)) p)
    {f : ℝ → Torus2 → 𝔤}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2))
      (Icc a b ×ˢ univ)) :
    IsClassicalSolOn (fun r φ y => covLap S.bracket (B r) φ y + f r y) (Icc a b)
      (fun t x => ∫ s in a..t, ∫ y, p (s - a) y (t - a) x (f s y)) := by
  by_cases hab : a < b
  · obtain ⟨w, A, hw, hw₀, _, hA⟩ := exists_smooth_forcedDivergenceHeatSlab_zero hab
      (fun j r => covLapFirstOrder S.bracket.toContinuousBilinearMap (B r) j)
      (fun r => covLapDivergencePotential S.bracket.toContinuousBilinearMap (B r)) f
      (contDiffOn_covLapFirstOrder_lift _ hB.1) (scalarDuhamel_potential_smooth
        S.bracket hab hB.1) hf
    have hwC : IsClassicalSolOn (fun r φ y => covLap S.bracket (B r) φ y + f r y) (Icc a b)
        (fun r y => w r y) := by
      refine ⟨hw, fun r hr x => ?_⟩
      have hr' : r ∈ Ioo a b := by simpa only [interior_Icc] using hr
      have hrI : r ∈ Icc a b := Ioo_subset_Icc_self hr'
      have hDer := (hA r hrI).1.hasDerivAt (Icc_mem_nhds hr'.1 hr'.2)
      have hEval := (ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt r hDer
      apply hEval.congr_deriv
      change A r x = covLap S.bracket (B r) (w r) x + f r x
      rw [(hA r hrI).2, scalarDuhamel_operator_eq S.bracket
        ((contDiff_torusLift_slice hB.1 hrI).of_le (by simp))
        ((contDiff_torusLift_slice (f := fun s y => w s y) hw hrI).of_le (by simp))]
    have hf' : ContinuousOn (fun z : ℝ × Torus2 => f z.1 z.2) (Icc a b ×ˢ univ) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_torusLift_slab hf.continuousOn).comp
        (((continuous_fst.comp continuous_subtype_val).subtype_mk (fun z => z.property.1)).prodMk
          (continuous_snd.comp continuous_subtype_val))
    have heq := eq_duhamel_isCovHeatKernel_bracket_horizon_of_isClassicalSolOn S hB hp hf' hwC
      (fun x => by rw [hw₀, ContinuousMap.zero_apply])
    have hOn (r : ℝ) (hr : r ∈ Icc a b) (x : Torus2) :
        (∫ s in a..r, ∫ y, p (s - a) y (r - a) x (f s y)) = w r x := by
      rcases hr.1.eq_or_lt with he | he
      · subst r
        simp [hw₀]
      · exact (heq r ⟨he, hr.2⟩ x).symm
    refine ⟨hw.congr (fun z hz => hOn z.1 hz.1 (torusProj z.2)), fun r hr x => ?_⟩
    have hr' : r ∈ Ioo a b := by simpa only [interior_Icc] using hr
    change HasDerivAt (fun t => ∫ s in a..t, ∫ y, p (s - a) y (t - a) x (f s y))
      (covLap S.bracket (B r) (fun y => ∫ s in a..r, ∫ z, p (s - a) z (r - a) y (f s z)) x +
        f r x) r
    rw [show (fun y => ∫ s in a..r, ∫ z, p (s - a) z (r - a) y (f s z)) = w r from
      funext (hOn r (Ioo_subset_Icc_self hr'))]
    exact (hwC.2 r hr x).congr_of_eventuallyEq
      (by filter_upwards [Icc_mem_nhds hr'.1 hr'.2] with s hs; exact hOn s hs x)
  · refine ⟨(contDiffOn_const (c := (0 : 𝔤))).congr (fun z hz => ?_), fun r hr => ?_⟩
    · have hz' : z.1 = a := le_antisymm (hz.1.2.trans (le_of_not_gt hab)) hz.1.1
      simp [hz']
    · rw [interior_Icc] at hr
      exact (hab (hr.1.trans hr.2)).elim

end YangMillsGlobal

end
