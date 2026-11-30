/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel

import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeClassical
import YangMillsGlobal.Heat.PositiveTimeDifferentiated
import YangMillsGlobal.Heat.PositiveTimeDuality
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.PositiveTimeEvolutionKernel
import YangMillsGlobal.Heat.PositiveTimeEvolutionKernelComposition
import YangMillsGlobal.Heat.PositiveTimeEvolutionKernelJoint
import YangMillsGlobal.Heat.PositiveTimeEvolutionKernelJointC1
import YangMillsGlobal.Heat.PositiveTimeEvolutionKernelSmooth
import YangMillsGlobal.Heat.PositiveTimeHigherTimeSpaceRegularity
import YangMillsGlobal.Heat.RoughCoefficientBounds

/-! # Closed-source scalar covariant heat kernel at a separated terminal time

For a background smooth on the closed window `[0, b]` and a skew action, the canonical lifted
kernel at the gap `(r, b)` gives one field `K r y x` on the closed source window `[0, a]`,
`a < b`. Its real cover lift is jointly smooth on `[0, a] × ℝ² × ℝ²`, it equals the scalar
covariant heat kernel `p r y b x` for `0 < r ≤ a`, and it obeys the diamagnetic bound
`‖K r y x‖ ≤ p_flat(b − r, x − y)` on all of `[0, a]`, including `r = 0`. This is the scalar
(Higgs) twin of `exists_curvatureKernel_closed_source_joint`, for the shifted restarted branch of
the jump (TeX L12423–12442, L13159–13182). The kernel `p` is only evaluated at strictly
positive source times; the endpoint value `K 0` is the lifted kernel, not `p 0`. -/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace YangMillsGlobal

/-! ## Closure at the left endpoint of `[0, a]` -/

private theorem scalarClosedSource_eventually_mem {a : ℝ} (ha : 0 < a) :
    ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 a := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha)]
    with r hr₀ hra
  exact ⟨hr₀, hra⟩

private theorem scalarClosedSource_le_at_zero {a : ℝ} (ha : 0 < a) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 a)) (hg : ContinuousOn g (Icc 0 a))
    (hfg : ∀ r ∈ Ioc 0 a, f r ≤ g r) : f 0 ≤ g 0 := by
  have h0 : (0 : ℝ) ∈ Icc 0 a := ⟨le_rfl, ha.le⟩
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 a] 0 :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      ((scalarClosedSource_eventually_mem ha).mono fun _ hr => Ioo_subset_Icc_self hr))
  exact le_of_tendsto_of_tendsto ((hf 0 h0).tendsto.mono_left hle)
    ((hg 0 h0).tendsto.mono_left hle)
    ((scalarClosedSource_eventually_mem ha).mono fun r hr => hfg r ⟨hr.1, hr.2.le⟩)

private theorem scalarClosedSource_continuousOn_heat_lag {a b : ℝ} (hab : a < b) (w : Torus2) :
    ContinuousOn (fun r => torusHeatKernel (b - r) w) (Icc 0 a) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective w
  exact contDiffOn_torusHeatKernel_lift.continuousOn.comp
    (((continuous_const (y := b)).sub continuous_id).prodMk
      (continuous_const (y := ξ))).continuousOn
    (fun r hr => show (b - r, ξ) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (Fin 2 → ℝ)) from
      ⟨sub_pos.mpr (hr.2.trans_lt hab), mem_univ _⟩)

section ScalarClosedSource

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Divergence-form coefficients of the scalar covariant Laplacian -/

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
private theorem scalarClosedSource_potential_smooth (A : 𝔤 →L[ℝ] E →L[ℝ] E)
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      covLapDivergencePotential A (B z.1) (torusProj z.2)) (Icc a b ×ˢ univ) := by
  rw [contDiffOn_infty]
  intro k
  have hZ := contDiffOn_covLapZerothOrder_lift A hab (m := (k : ℕ∞ω))
    (by simpa only [Nat.cast_succ] using (contDiffOn_infty.mp hB) k.succ)
  have hD (j : Fin 2) := contDiffOn_torusPartial_lift
    (f := fun r => covLapFirstOrder A (B r) j) hab (m := (k : ℕ∞ω))
    (by simpa only [Nat.cast_succ] using (contDiffOn_infty.mp
      (contDiffOn_covLapFirstOrder_lift A hB j)) k.succ) j
  simpa only [covLapDivergencePotential, Fin.sum_univ_two] using hZ.sub ((hD 0).add (hD 1))

private theorem scalarClosedSource_operator_eq (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {t : ℝ} {u : Torus2 → E}
    (hB : ContDiff ℝ 1 (B t ∘ torusProj)) (hu : ContDiff ℝ 2 (u ∘ torusProj)) (x : Torus2) :
    torusDivergenceHeatOperator
      (fun j s => covLapFirstOrder act.toContinuousBilinearMap (B s) j)
      (fun s => covLapDivergencePotential act.toContinuousBilinearMap (B s)) t u x =
      covLap act (B t) u x := by
  have hAct : (ContinuousLinearMap.coeLM ℝ).comp
      act.toContinuousBilinearMap.toLinearMap = act := by
    ext X v
    exact act.toContinuousBilinearMap_apply X v
  have h := covLap_eq_sum_torusPartial_add act.toContinuousBilinearMap hB hu x
  rw [hAct] at h
  rw [h]
  simp only [torusDivergenceHeatOperator, covLapDivergencePotential, sub_add_cancel,
    Finset.sum_add_distrib, add_assoc]

/-! ## The closed-source kernel -/

/-- Internal (L12423–12442 and L13159–13182, scalar/Higgs closed-source kernel for the shifted
restarted branch of the jump). Let `B` be smooth on the closed window `[0, b]`, `act` a skew
action, and `p` a scalar covariant heat kernel on `(0, T]`, `b ≤ T`. For `0 < a < b` there is a
field `K` on the closed source window whose real cover lift is jointly smooth on
`[0, a] × ℝ² × ℝ²`, which equals `p r y b x` for `0 < r ≤ a`, and which satisfies the
diamagnetic bound `‖K r y x‖ ≤ torusHeatKernel (b − r) (x − y)` for all `r ∈ [0, a]`. The value
`K 0` is the canonical lifted kernel at the gap `(0, b)`; `p` is used only at positive source
times. -/
theorem exists_covHeatKernel_closed_source_joint (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc 0 b ×ˢ univ))
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p) :
    ∃ K : ℝ → Torus2 → Torus2 → E →L[ℝ] E,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
          K q.1 (torusProj q.2.1) (torusProj q.2.2))
        (Icc 0 a ×ˢ univ) ∧
      (∀ r ∈ Ioc 0 a, ∀ y x, K r y x = p r y b x) ∧
      ∀ r ∈ Icc 0 a, ∀ y x, ‖K r y x‖ ≤ torusHeatKernel (b - r) (x - y) := by
  let A : 𝔤 →L[ℝ] E →L[ℝ] E := act.toContinuousBilinearMap
  let D (j : Fin 2) (s : ℝ) := covLapFirstOrder A (B s) j
  let c (s : ℝ) := covLapDivergencePotential A (B s)
  have hb₀ : 0 < b := ha.trans hab
  have hD (j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => D j q.1 (torusProj q.2)) (Icc 0 b ×ˢ univ) :=
    contDiffOn_covLapFirstOrder_lift A hB j
  have hc : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => c q.1 (torusProj q.2)) (Icc 0 b ×ˢ univ) :=
    scalarClosedSource_potential_smooth A hb₀ hB
  let hD₃ (j : Fin 2) := (hD j).of_le (show (3 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
  let hc₂ := hc.of_le (show (2 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
  let K (r : ℝ) (y x : Torus2) : E →L[ℝ] E :=
    if hr : 0 ≤ r ∧ r < b ∧ b ≤ b then
      liftedHeatKernelAtTimeGap D c hD₃ hc₂ ⟨(r, b), hr⟩ (y, x) else 0
  -- joint smoothness through the closed source face
  have hJoint : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) => K q.1 (torusProj q.2.1) (torusProj q.2.2))
      (Icc 0 a ×ˢ univ) := by
    have hMap : MapsTo
        (fun q : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) => ((q.1, q.2.1), (b, q.2.2)))
        (Icc (0 : ℝ) a ×ˢ univ)
        {q : (ℝ × (Fin 2 → ℝ)) × (ℝ × (Fin 2 → ℝ)) |
          0 ≤ q.1.1 ∧ q.1.1 < q.2.1 ∧ q.2.1 ≤ b} :=
      fun _ hq => ⟨hq.1.1, hq.1.2.trans_lt hab, le_rfl⟩
    exact (contDiffOn_infty_liftedHeatKernelOnRealTimeSpace D c hD hc).comp
      ((contDiff_fst.prodMk contDiff_snd.fst).prodMk
        (contDiff_const.prodMk contDiff_snd.snd)).contDiffOn hMap
  -- identification with the actual kernel at strictly positive source times
  have hId : ∀ r ∈ Ioc 0 a, ∀ y x, K r y x = p r y b x := by
    intro r hr y x
    have hrb : r < b := hr.2.trans_lt hab
    have hGap0 : 0 ≤ r ∧ r < b ∧ b ≤ b := ⟨hr.1.le, hrb, le_rfl⟩
    let hGap : LiftedHeatTimeGap 0 b := ⟨(r, b), hGap0⟩
    have hF : IsFundamentalSolOn (fun t => covLap act (B t)) T p := hp
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    let q (η : Fin 2 → ℝ) : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) := (r, η, ξ)
    have hq : ContDiff ℝ (⊤ : ℕ∞) q :=
      contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
    have hqK : MapsTo q univ (Icc (0 : ℝ) a ×ˢ univ) :=
      fun _ _ => ⟨⟨hr.1.le, hr.2⟩, mem_univ _⟩
    have hKs : ContDiff ℝ (⊤ : ℕ∞) ((fun z => K r z (torusProj ξ)) ∘ torusProj) :=
      contDiffOn_univ.mp (hJoint.comp hq.contDiffOn hqK)
    let q' (η : Fin 2 → ℝ) : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) := (r, η, b, ξ)
    have hq' : ContDiff ℝ (⊤ : ℕ∞) q' :=
      contDiff_const.prodMk (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))
    have hqp : MapsTo q' univ
        {q : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) | 0 < q.1 ∧ q.1 < q.2.2.1 ∧ q.2.2.1 ≤ T} :=
      fun _ _ => ⟨hr.1, hrb, hb⟩
    have hps : ContDiff ℝ (⊤ : ℕ∞) ((fun z => p r z b (torusProj ξ)) ∘ torusProj) :=
      contDiffOn_univ.mp (hF.1.comp hq'.contDiffOn hqp)
    have hSub : Icc r b ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Icc 0 b ×ˢ univ :=
      Set.prod_mono (Icc_subset_Icc_left hr.1.le) Subset.rfl
    have hBr := hB.mono hSub
    let hDr (j : Fin 2) := (hD j).mono hSub
    let hcr := hc.mono hSub
    let hD₁ (j : Fin 2) := (hDr j).of_le (show (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
    let hc₁ := hcr.of_le (show (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
    have hKz (z : Torus2) :
        K r z (torusProj ξ) = liftedHeatKernelAtTimeGap D c hD₃ hc₂ hGap (z, torusProj ξ) :=
      dite_eq_left hGap0
    have hTest : ∀ φ : Torus2 → E, ContDiff ℝ (⊤ : ℕ∞) (φ ∘ torusProj) →
        (∫ z, K r z (torusProj ξ) (φ z)) = ∫ z, p r z b (torusProj ξ) (φ z) := by
      intro φ hφ
      let f : C(Torus2, E) := ⟨φ, continuous_of_continuous_comp_torusProj hφ.continuous⟩
      have hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj) := hφ
      -- the lifted kernel represents the endpoint evolution
      have hKer := isTorusIntegralKernel_liftedHeatKernel hrb D c
        (fun j => (hD₃ j).mono hSub) (hc₂.mono hSub) f (torusProj ξ)
      have hLeft : (∫ z, K r z (torusProj ξ) (φ z)) =
          liftedHeatEndpointCLM hrb D c hD₁ hc₁ f (torusProj ξ) := by
        refine Eq.trans ?_ hKer.symm
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        exact congrArg (fun L : E →L[ℝ] E => L (φ z)) (hKz z)
      -- the lifted path is a classical solution of the covariant heat equation
      let w := liftedHeatPathCLM hrb D c hD₁ hc₁ f
      let W (s : ℝ) := IccExtend hrb.le w s
      have hw := isLiftedHeatSlabMild_liftedHeatPathCLM hrb D c hD₁ hc₁ f
      have hwC : IsClassicalSolOn (fun s => covLap act (B s)) (Icc r b)
          (fun s y => W s y) := by
        refine ⟨contDiffOn_infty_liftedDivergenceHeatSlabMild hrb D c hDr hcr f w hw hf, ?_⟩
        intro s hs y
        rw [interior_Icc] at hs
        obtain ⟨P, hP, hPy⟩ := exists_hasDerivAt_heatSlabMild hrb D c
          (fun j => (hDr j).of_le (by simp)) (hcr.of_le (by simp)) f w hw hs
        have hTime := (ContinuousMap.evalCLM ℝ y).hasFDerivAt.comp_hasDerivAt s hP
        have hWs : W s = w ⟨s, Ioo_subset_Icc_self hs⟩ :=
          IccExtend_of_mem hrb.le w (Ioo_subset_Icc_self hs)
        have hw₂ : ContDiff ℝ 2 (W s ∘ torusProj) := by
          rw [hWs]
          exact contDiff_two_of_heatSlabMild hrb D c (fun j => (hDr j).of_le (by simp))
            (hcr.of_le (by simp)) f w hw ⟨s, hs.1, hs.2.le⟩
        have hPy' : P y = covLap act (B s) (W s) y := by
          rw [← scalarClosedSource_operator_eq act
            ((contDiff_torusLift_slice hBr (Ioo_subset_Icc_self hs)).of_le (by simp)) hw₂ y, hWs]
          exact hPy y
        exact hTime.congr_deriv hPy'
      -- the actual kernel's solution from the same smooth datum
      obtain ⟨v, hv, hv₀, hVert⟩ := hF.2 r ⟨hr.1, hrb.trans_le hb⟩ φ hφ
      have hvC : IsClassicalSolOn (fun s => covLap act (B s)) (Icc r b) v :=
        ⟨hv.1.mono (Set.prod_mono (Icc_subset_Icc_right hb) Subset.rfl),
          fun s hs => hv.2 s (interior_mono (Icc_subset_Icc_right hb) hs)⟩
      have hW₀ : W r = f := by
        change IccExtend hrb.le w r = f
        rw [IccExtend_of_mem hrb.le w ⟨le_rfl, hrb.le⟩]
        exact hw.initial
      have hInit : (fun y => W r y) = v r := by
        rw [hv₀]
        funext y
        exact congrArg (fun g : C(Torus2, E) => g y) hW₀
      have hU := eqOn_isClassicalSolOn_covLap act hskew hrb hBr hwC hvC hInit
        ⟨hrb.le, le_rfl⟩
      have hWb : W b = liftedHeatEndpointCLM hrb D c hD₁ hc₁ f :=
        IccExtend_of_mem hrb.le w ⟨hrb.le, le_rfl⟩
      exact hLeft.trans ((congrArg (fun k : C(Torus2, E) => k (torusProj ξ)) hWb).symm.trans
        ((congrFun hU (torusProj ξ)).trans (hVert b ⟨hrb, hb⟩ (torusProj ξ))))
    exact congrFun (eq_of_integral_kernel_apply_eq hKs hps hTest) y
  -- diamagnetic bound at positive source times
  have hPos : ∀ r ∈ Ioc 0 a, ∀ y x, ‖K r y x‖ ≤ torusHeatKernel (b - r) (x - y) := by
    intro r hr y x
    have hrb : r < b := hr.2.trans_lt hab
    rw [hId r hr y x]
    exact Proofs.norm_isCovHeatKernel_le_torusHeatKernel_of_skew act hskew hp hr.1 hrb hb
      (fun s hs => (contDiff_torusLift_slice hB
        ⟨hr.1.le.trans hs.1.le, hs.2.le⟩).of_le (by simp)) y x
  refine ⟨K, hJoint, hId, fun r hr y x => ?_⟩
  rcases hr.1.eq_or_lt with h0 | hr0
  · -- the closed endpoint `r = 0`, by continuity from `(0, a]`
    subst h0
    obtain ⟨η, rfl⟩ := torusProj_surjective y
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    have hKr : ContinuousOn (fun s : ℝ => K s (torusProj η) (torusProj ξ)) (Icc 0 a) :=
      hJoint.continuousOn.comp
        (continuous_id.prodMk (continuous_const (y := (η, ξ)))).continuousOn
        (fun s hs => show (s, η, ξ) ∈
          Icc (0 : ℝ) a ×ˢ (univ : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ))) from ⟨hs, mem_univ _⟩)
    let g (s : ℝ) := torusHeatKernel (b - s) (torusProj ξ - torusProj η)
    have hg : ContinuousOn g (Icc 0 a) :=
      scalarClosedSource_continuousOn_heat_lag hab (torusProj ξ - torusProj η)
    have hg0 : 0 ≤ g 0 :=
      (torusHeatKernel_pos (show (0 : ℝ) < b - 0 by linarith) _).le
    refine (K 0 (torusProj η) (torusProj ξ)).opNorm_le_bound hg0 fun v => ?_
    have hKv : ContinuousOn (fun s : ℝ => ‖K s (torusProj η) (torusProj ξ) v‖) (Icc 0 a) :=
      (hKr.clm_apply continuousOn_const).norm
    exact scalarClosedSource_le_at_zero ha hKv (hg.mul continuousOn_const) fun s hs =>
      ((K s (torusProj η) (torusProj ξ)).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hPos s hs (torusProj η) (torusProj ξ)) (norm_nonneg v))
  · exact hPos r ⟨hr0, hr.2⟩ y x

end ScalarClosedSource

end YangMillsGlobal

end
