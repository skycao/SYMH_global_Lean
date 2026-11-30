/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Topology.ContinuousMap.Compact
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel
import Mathlib.Analysis.Calculus.ContDiff.Operations
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.Curvature2d
import Mathlib.Topology.Order.ProjIcc

/-! # Fixed-gap pointwise bounds for the curvature-coupled heat kernel -/

public section

namespace YangMillsGlobal.Proofs

open MeasureTheory Set

variable {𝔨 E : Type*}
    [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def diagonalHeatAction (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) :
    𝔨 →ₗ[ℝ] OneFormVal E →ₗ[ℝ] OneFormVal E :=
  LinearMap.mk₂ ℝ (fun X u => WithLp.toLp 2 (fun j => act X (u j)))
    (fun X Y u => by
      apply PiLp.ext
      intro j
      change act (X + Y) (u j) = act X (u j) + act Y (u j)
      simp)
    (fun c X u => by
      apply PiLp.ext
      intro j
      change act (c • X) (u j) = c • act X (u j)
      simp)
    (fun X u v => by
      apply PiLp.ext
      intro j
      change act X (u j + v j) = act X (u j) + act X (v j)
      simp)
    (fun c X u => by
      apply PiLp.ext
      intro j
      change act X (c • u j) = c • act X (u j)
      simp)

omit [FiniteDimensional ℝ 𝔨] [FiniteDimensional ℝ E] in
private theorem diagonalHeatAction_skew (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    (X : 𝔨) (u v : OneFormVal E) :
    inner ℝ (diagonalHeatAction act X u) v = -inner ℝ u (diagonalHeatAction act X v) := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two]
  change inner ℝ (act X (u 0)) (v 0) + inner ℝ (act X (u 1)) (v 1) =
    -(inner ℝ (u 0) (act X (v 0)) + inner ℝ (u 1) (act X (v 1)))
  rw [hskew X (u 0), hskew X (u 1)]
  ring

omit [FiniteDimensional ℝ E] in
private theorem torusPartial_oneForm_component {u : Torus2 → OneFormVal E}
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) (j i : Fin 2) (x : Torus2) :
    torusPartial j (fun y => u y i) x = torusPartial j u x i := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i
  have hud := hu.differentiable (by simp) y
  have h := P.hasFDerivAt.comp y hud.hasFDerivAt
  change HasFDerivAt ((fun z => u z i) ∘ torusProj) _ y at h
  rw [torusPartial_torusProj h.differentiableAt, torusPartial_torusProj hud, h.fderiv]
  rfl

private theorem diagonal_covLap_eq_covLapOneForm (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    {A : Torus2 → OneFormVal 𝔨} {u : Torus2 → OneFormVal E}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 2 (u ∘ torusProj)) (x : Torus2) :
    covLap (diagonalHeatAction act) A u x = covLapOneForm act A u x := by
  let P (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i
  have hD {v : Torus2 → OneFormVal E} (hv : ContDiff ℝ 1 (v ∘ torusProj))
      (j i : Fin 2) (y : Torus2) :
      covD (diagonalHeatAction act) A j v y i = covD act A j (fun z => v z i) y := by
    change torusPartial j v y i + act (A y j) (v y i) =
      torusPartial j (fun z => v z i) y + act (A y j) (v y i)
    rw [torusPartial_oneForm_component hv]
  apply PiLp.ext
  intro i
  change P i (∑ j, covD (diagonalHeatAction act) A j
    (covD (diagonalHeatAction act) A j u) x) =
    ∑ j, covD act A j (covD act A j (fun y => u y i)) x
  rw [map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hv : ContDiff ℝ 1 (covD (diagonalHeatAction act) A j u ∘ torusProj) :=
    contDiff_covD_comp_torusProj _ hA (by simpa only [one_add_one_eq_two] using hu) j
  change covD (diagonalHeatAction act) A j (covD (diagonalHeatAction act) A j u) x i = _
  rw [hD hv, funext (hD (hu.of_le (by simp)) j i)]

/-- The two-form coefficients assembled as endomorphisms of the one-form carrier. -/
@[expose] noncomputable def curvatureHeatAction (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) :
    (Fin 2 → Fin 2 → 𝔨) →L[ℝ] OneFormVal E →L[ℝ] OneFormVal E :=
  (LinearMap.mk₂ ℝ (fun F u => WithLp.toLp 2 (fun j => ∑ l : Fin 2, act (F j l) (u l)))
    (fun F G u => by
      apply PiLp.ext
      intro j
      change (∑ l : Fin 2, act (F j l + G j l) (u l)) =
        (∑ l : Fin 2, act (F j l) (u l)) + ∑ l : Fin 2, act (G j l) (u l)
      simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib])
    (fun c F u => by
      apply PiLp.ext
      intro j
      change (∑ l : Fin 2, act (c • F j l) (u l)) = c • ∑ l : Fin 2, act (F j l) (u l)
      simp only [map_smul, LinearMap.smul_apply, Finset.smul_sum])
    (fun F u v => by
      apply PiLp.ext
      intro j
      change (∑ l : Fin 2, act (F j l) (u l + v l)) =
        (∑ l : Fin 2, act (F j l) (u l)) + ∑ l : Fin 2, act (F j l) (v l)
      simp only [map_add, Finset.sum_add_distrib])
    (fun c F u => by
      apply PiLp.ext
      intro j
      change (∑ l : Fin 2, act (F j l) (c • u l)) = c • ∑ l : Fin 2, act (F j l) (u l)
      simp only [map_smul, Finset.smul_sum])).toContinuousBilinearMap

variable {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The zeroth-order curvature coupling in the covariant one-form heat equation. -/
@[expose] noncomputable def curvatureHeatPotential (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔨) (x : Torus2) :
    OneFormVal E →L[ℝ] OneFormVal E :=
  (2 : ℝ) • curvatureHeatAction act (curvature S A x)

theorem curvatureHeatPotential_apply (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔨) (x : Torus2) (v : OneFormVal E) :
    curvatureHeatPotential S act A x v = (2 : ℝ) • curvAct S act A x v :=
  rfl

private theorem continuous_curvature_slab (S : YMHSetting n 𝔨 V) {s t : ℝ} (hst : s < t)
    {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s t ×ˢ univ)) :
    Continuous (fun q : Icc s t × Torus2 => curvature S (B q.1) q.2) := by
  have hF (i j : Fin 2) : Continuous (fun q : Icc s t × Torus2 => curvature S (B q.1) q.2 i j) := by
    apply continuous_torusLift_slab (f := fun r x => curvature S (B r) x i j)
    have hc (k : Fin 2) :
        ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2) k)
          (Icc s t ×ˢ univ) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔨) k).contDiff.comp_contDiffOn hB
    have hp (j k : Fin 2) := contDiffOn_torusPartial_lift
      (f := fun r x => B r x k) hst (m := 0) (by simpa only [zero_add] using hc k) j
    have hb := (S.bracket.toContinuousBilinearMap.continuous.comp_continuousOn
      (hc i).continuousOn).clm_apply (hc j).continuousOn
    exact ((hp i j).continuousOn.sub (hp j i).continuousOn).add hb
  exact continuous_pi fun i => continuous_pi (hF i)

private theorem continuous_curvatureHeatPotential_slab (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) {s t : ℝ} (hst : s < t)
    {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s t ×ˢ univ)) :
    Continuous (fun q : Icc s t × Torus2 => curvatureHeatPotential S act (B q.1) q.2) := by
  change Continuous (fun q : Icc s t × Torus2 =>
    (2 : ℝ) • curvatureHeatAction act (curvature S (B q.1) q.2))
  exact ((curvatureHeatAction act).continuous.comp
    (continuous_curvature_slab S hst hB)).const_smul (2 : ℝ)

private theorem continuous_at_slab_slice {W : Type*} [TopologicalSpace W]
    {F : ℝ → Torus2 → W} {s t r : ℝ} (hr : r ∈ Icc s t)
    (hF : Continuous (fun q : Icc s t × Torus2 => F q.1 q.2)) : Continuous (F r) := by
  let p (z : Torus2) : Icc s t × Torus2 := (⟨r, hr⟩, z)
  change Continuous ((fun q : Icc s t × Torus2 => F q.1 q.2) ∘ p)
  exact hF.comp (continuous_const.prodMk continuous_id)

private theorem slab_subset_positive {a b T : ℝ} (ha : 0 < a) (hb : b ≤ T) :
    (Icc a b : Set ℝ) ⊆ Ioc 0 T :=
  fun _ hr => ⟨ha.trans_le hr.1, hr.2.trans hb⟩

/-- Pointwise bound for the curvature-coupled kernel with the spatial supremum of
the exact curvature potential in the exponential. -/
theorem norm_isCovHeatKernelCurv_le_torusHeatKernel
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Ioc 0 T ×ˢ univ))
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T) (y x : Torus2) :
    ‖q s y t x‖ ≤
      Real.exp (∫ r in s..t, ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) *
        torusHeatKernel (t - s) (x - y) := by
  have hslab {a b : ℝ} (ha : 0 < a) (hb : b ≤ T) :
      ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
        (Icc a b ×ˢ univ) :=
    hB.mono (fun _ hp => ⟨slab_subset_positive ha hb hp.1, hp.2⟩)
  have hSlice (r : ℝ) (hr : r ∈ Ioc 0 T) :
      Continuous (curvatureHeatPotential S act (B r)) := by
    have hr₂ : r / 2 < r := by linarith [hr.1]
    have hC : Continuous (fun p : Icc (r / 2) T × Torus2 =>
        curvatureHeatPotential S act (B p.1) p.2) :=
      continuous_curvatureHeatPotential_slab S act (s := r / 2) (t := T) (B := B)
        (hr₂.trans_le hr.2) (hslab (half_pos hr.1) le_rfl)
    exact continuous_at_slab_slice (F := fun r => curvatureHeatPotential S act (B r))
      ⟨hr₂.le, hr.2⟩ hC
  let R (r : ℝ) : C(Torus2, OneFormVal E →L[ℝ] OneFormVal E) :=
    if hr : r ∈ Ioc 0 T then ⟨curvatureHeatPotential S act (B r), hSlice r hr⟩ else 0
  have hRapply {r : ℝ} (hr : r ∈ Ioc 0 T) (z : Torus2) :
      R r z = curvatureHeatPotential S act (B r) z := by
    simp only [R, dite_eq_left hr, ContinuousMap.coe_mk]
  have hcR : ContinuousOn R (Icc s t) := by
    let H : C(Icc s t × Torus2, OneFormVal E →L[ℝ] OneFormVal E) :=
      ⟨_, continuous_curvatureHeatPotential_slab S act hst (hslab hs ht)⟩
    rw [continuousOn_iff_continuous_domRestrict]
    convert H.curry.continuous using 1
    funext r
    apply ContinuousMap.ext
    intro z
    exact hRapply (slab_subset_positive hs ht r.property) z
  have hBslice {r : ℝ} (hr : r ∈ Ioc 0 T) : ContDiff ℝ 1 (B r ∘ torusProj) :=
    contDiff_torusLift_slice hB hr
  have hq' : IsFundamentalSolOn
      (fun r f z => covLap (diagonalHeatAction act) (B r) f z + R r z (f z)) T q := by
    refine ⟨hq.1, ?_⟩
    intro a ha φ hφ
    obtain ⟨u, hu, h₀, hRep⟩ := hq.2 a ha φ hφ
    refine ⟨u, ⟨hu.1, ?_⟩, h₀, hRep⟩
    intro r hr z
    have hrS := interior_subset hr
    have hrP : r ∈ Ioc 0 T := slab_subset_positive ha.1 le_rfl hrS
    have huS : ContDiff ℝ 2 (u r ∘ torusProj) :=
      contDiff_torusLift_slice (hu.1.of_le (by simp)) hrS
    change HasDerivAt (fun a => u a z)
      (covLap (diagonalHeatAction act) (B r) (u r) z + R r z (u r z)) r
    rw [diagonal_covLap_eq_covLapOneForm act (hBslice hrP) huS,
      hRapply hrP, curvatureHeatPotential_apply, ← covLapCurv]
    exact hu.2 r hr z
  have hdom := norm_fundamentalSol_covLap_add_potential_le_torusHeatKernel
    (diagonalHeatAction act) (diagonalHeatAction_skew act hskew) (R := R) hq' hs hst ht
    (fun r hr => hBslice (slab_subset_positive hs ht (Ioo_subset_Icc_self hr))) hcR y x
  let : NormedAddCommGroup (OneFormVal E →L[ℝ] OneFormVal E) :=
    ContinuousLinearMap.toNormedAddCommGroup
  have hI : (∫ r in s..t, ‖R r‖) =
      ∫ r in s..t, ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖ := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hst.le] at hr
    simp_rw [ContinuousMap.norm_eq_iSup_norm, hRapply (slab_subset_positive hs ht hr)]
  rwa [hI] at hdom

private theorem continuousOn_iSup_norm_of_slab
    {W : Type*} [NormedAddCommGroup W] {F : ℝ → Torus2 → W} {s t : ℝ}
    (hF : Continuous (fun q : Icc s t × Torus2 => F q.1 q.2)) :
    ContinuousOn (fun r => ⨆ z : Torus2, ‖F r z‖) (Icc s t) := by
  let H : C(Icc s t × Torus2, W) := ⟨_, hF⟩
  rw [continuousOn_iff_continuous_domRestrict]
  convert H.curry.continuous.norm using 1
  funext r
  exact (ContinuousMap.norm_eq_iSup_norm (H.curry r)).symm

/-- The bracket potential is controlled by the independent curvature component. -/
theorem norm_curvatureHeatPotential_bracket_le (S : YMHSetting n 𝔨 V)
    (A : Torus2 → OneFormVal 𝔨) (x : Torus2) :
    ‖curvatureHeatPotential S S.bracket A x‖ ≤
      2 * ‖S.bracket.toContinuousBilinearMap‖ * ‖curvature S A x 0 1‖ := by
  let C := ‖S.bracket.toContinuousBilinearMap‖
  let F := curvature S A x 0 1
  have hC : 0 ≤ C * ‖F‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hC' : 0 ≤ 2 * C * ‖F‖ := mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))
    (norm_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound _ hC'
  intro v
  have h₀ : curvAct S S.bracket A x v 0 = S.bracket F (v 1) := by
    change (∑ j, S.bracket (curvature S A x 0 j) (v j)) = _
    rw [Fin.sum_univ_two, curvature_self, map_zero, LinearMap.zero_apply, zero_add]
  have h₁ : curvAct S S.bracket A x v 1 = -S.bracket F (v 0) := by
    change (∑ j, S.bracket (curvature S A x 1 j) (v j)) = _
    rw [Fin.sum_univ_two, curvature_self, curvature_swap S A x 0 1,
      map_zero, LinearMap.zero_apply, map_neg, LinearMap.neg_apply, add_zero]
  have hsq : ‖curvAct S S.bracket A x v‖ ^ 2 ≤ (C * ‖F‖ * ‖v‖) ^ 2 := calc
    _ = ‖S.bracket F (v 1)‖ ^ 2 + ‖S.bracket F (v 0)‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, h₀, h₁, norm_neg]
    _ ≤ (C * ‖F‖ * ‖v 1‖) ^ 2 + (C * ‖F‖ * ‖v 0‖) ^ 2 :=
      add_le_add
        (pow_le_pow_left₀ (norm_nonneg _) (S.bracket.toContinuousBilinearMap.le_opNorm₂ F (v 1)) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (S.bracket.toContinuousBilinearMap.le_opNorm₂ F (v 0)) 2)
    _ = _ := by
      rw [mul_pow _ ‖v‖, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      ring
  have hnorm := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg v))).mp hsq
  rw [curvatureHeatPotential_apply, norm_smul, Real.norm_of_nonneg (by norm_num)]
  calc
    2 * ‖curvAct S S.bracket A x v‖ ≤ 2 * (C * ‖F‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left hnorm (by norm_num)
    _ = _ := by ring

/-- On the adjoint one-form carrier the curvature-coupled kernel has the
exponential loss controlled by the integrated spatial supremum of curvature. -/
theorem norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel
    (S : YMHSetting n 𝔨 V) {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔨 →L[ℝ] OneFormVal 𝔨}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T) (y x : Torus2) :
    ‖q s y t x‖ ≤
      Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
        (∫ r in s..t, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖)) *
        torusHeatKernel (t - s) (x - y) := by
  have hSmooth : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Ioc 0 T ×ˢ univ) := hB.1.of_le (by simp)
  have hslab := hSmooth.mono (fun _ hp => ⟨slab_subset_positive hs ht hp.1, hp.2⟩ :
    Icc s t ×ˢ univ ⊆ Ioc 0 T ×ˢ (univ : Set (Fin 2 → ℝ)))
  have hP := continuous_curvatureHeatPotential_slab S S.bracket hst hslab
  have hF : Continuous (fun p : Icc s t × Torus2 => curvature S (B p.1) p.2 0 1) := by
    have hRow : Continuous (fun p : Icc s t × Torus2 => curvature S (B p.1) p.2 0) :=
      (continuous_apply (0 : Fin 2)).comp (continuous_curvature_slab S hst hslab)
    exact (continuous_apply (1 : Fin 2)).comp hRow
  have hP_int := (continuousOn_iSup_norm_of_slab
    (F := fun r => curvatureHeatPotential S S.bracket (B r)) hP).intervalIntegrable_of_Icc
      (μ := volume) hst.le
  have hF_cont := continuousOn_iSup_norm_of_slab (F := fun r z => curvature S (B r) z 0 1) hF
  have hdom := norm_isCovHeatKernelCurv_le_torusHeatKernel
    S S.bracket S.inner_bracket_left hSmooth hq hs hst ht y x
  have hI : (∫ r in s..t, ⨆ z : Torus2, ‖curvatureHeatPotential S S.bracket (B r) z‖) ≤
      2 * ‖S.bracket.toContinuousBilinearMap‖ *
        (∫ r in s..t, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hst.le hP_int
      ((hF_cont.const_mul _).intervalIntegrable_of_Icc hst.le) ?_
    intro r hr
    let C : C(Torus2, 𝔨) := ⟨fun z => curvature S (B r) z 0 1,
      continuous_at_slab_slice (F := fun r z => curvature S (B r) z 0 1) hr hF⟩
    apply ciSup_le
    intro z
    rw [show (⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) = ‖C‖ from
      (ContinuousMap.norm_eq_iSup_norm C).symm]
    exact (norm_curvatureHeatPotential_bracket_le S (B r) z).trans
      (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm C z)
        (mul_nonneg (by norm_num) (norm_nonneg _)))
  exact hdom.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hI)
    (torusHeatKernel_pos (sub_pos.mpr hst) _).le)

end YangMillsGlobal.Proofs
