/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import YangMillsGlobal.Frozen.Heat.CovLap
public import YangMillsGlobal.Frozen.Setting.CovDivCurvature
public import YangMillsGlobal.Frozen.Setting.TorusProj

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import YangMillsGlobal.Prelim.CovarianceIdentities
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Commutators of covariant derivatives (TeX L2708–2764)

All identities are stated for an infinitesimal action `act` that turns the bracket into the
commutator: the adjoint action (`YMHSetting.bracket_act`) and `ρ_*` (`YMHSetting.ρStar_act`). -/

public section

open Set

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### Representation property of the two actions -/

/-- The adjoint action turns the bracket into the commutator (Jacobi identity). -/
theorem YMHSetting.bracket_act (S : YMHSetting n 𝔤 V) (X Y v : 𝔤) :
    S.bracket (S.bracket X Y) v = S.bracket X (S.bracket Y v) - S.bracket Y (S.bracket X v) := by
  rw [S.bracket_leibniz X Y v]
  abel

/-- The Higgs action turns the bracket into the commutator. -/
theorem YMHSetting.ρStar_act (S : YMHSetting n 𝔤 V) (X Y : 𝔤) (v : V) :
    let act : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] V := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
    act (S.bracket X Y) v = act X (act Y v) - act Y (act X v) := by
  change S.ρStar (S.bracket X Y) v = S.ρStar X (S.ρStar Y v) - S.ρStar Y (S.ρStar X v)
  rw [S.ρStar_bracket, sub_apply]
  rfl

private theorem covComm_torusPartial_act {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {a : Torus2 → 𝔤} {f : Torus2 → E}
    (ha : Differentiable ℝ (a ∘ torusProj)) (hf : Differentiable ℝ (f ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    torusPartial j (fun y => act (a y) (f y)) x =
      act (torusPartial j a x) (f x) + act (a x) (torusPartial j f x) := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  let br := act.toContinuousBilinearMap
  have hleft := br.hasFDerivAt.comp y (ha y).hasFDerivAt
  have hd := hleft.clm_apply (hf y).hasFDerivAt
  change HasFDerivAt ((fun z : Torus2 => act (a z) (f z)) ∘ torusProj) _ y at hd
  rw [torusPartial_torusProj hd.differentiableAt j, torusPartial_torusProj (ha y) j,
    torusPartial_torusProj (hf y) j, hd.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, Function.comp_apply, br,
    LinearMap.toContinuousBilinearMap_apply, add_comm]

/-! ### Regularity bookkeeping -/

private theorem covComm_contDiff_covD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {A : Torus2 → OneFormVal 𝔤}
    {l : Fin 2} {m k : WithTop ℕ∞} (hA : ContDiff ℝ m ((fun y => A y l) ∘ torusProj))
    (hmk : m + 1 ≤ k) {f : Torus2 → E} (hf : ContDiff ℝ k (f ∘ torusProj)) :
    ContDiff ℝ m (covD act A l f ∘ torusProj) := by
  have hpart : ContDiff ℝ m (torusPartial l f ∘ torusProj) := by
    rw [torusPartial_lift_eq
      ((hf.of_le (le_add_self.trans hmk)).differentiable (by simp)) l]
    exact (hf.fderiv_right hmk).clm_apply contDiff_const
  exact hpart.add ((act.toContinuousBilinearMap.contDiff.comp hA).clm_apply
    (hf.of_le (le_self_add.trans hmk)))

private theorem covComm_contDiff_curvature (S : YMHSetting n 𝔤 V) {A : Torus2 → OneFormVal 𝔤}
    {m k : WithTop ℕ∞} (hA : ∀ i, ContDiff ℝ k ((fun y => A y i) ∘ torusProj))
    (hmk : m + 1 ≤ k) (j l : Fin 2) :
    ContDiff ℝ m ((fun y => curvature S A y j l) ∘ torusProj) := by
  have hp (i r : Fin 2) : ContDiff ℝ m (torusPartial i (fun y => A y r) ∘ torusProj) := by
    rw [torusPartial_lift_eq
      (((hA r).of_le (le_add_self.trans hmk)).differentiable (by simp)) i]
    exact ((hA r).fderiv_right hmk).clm_apply contDiff_const
  exact ((hp j l).sub (hp l j)).add
    ((S.bracket.toContinuousBilinearMap.contDiff.comp
      ((hA j).of_le (le_self_add.trans hmk))).clm_apply
      ((hA l).of_le (le_self_add.trans hmk)))

/-! ### Linearity, Leibniz rule, curvature commutator -/

omit [FiniteDimensional ℝ 𝔤] in
private theorem covComm_covD_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤) {f g : Torus2 → E}
    (hf : Differentiable ℝ (f ∘ torusProj)) (hg : Differentiable ℝ (g ∘ torusProj))
    (l : Fin 2) (x : Torus2) :
    covD act A l (fun y => f y + g y) x = covD act A l f x + covD act A l g x := by
  unfold covD
  rw [show (fun y => f y + g y) = f + g from rfl, torusPartial_add_lift hf hg]
  simp only [Pi.add_apply, map_add]
  abel

/-- Equivariant Leibniz rule (L2716, L2738): `∇_j (act(φ) ψ) = act(∇_j φ) ψ + act(φ) ∇_j ψ`. -/
theorem covD_act_apply (S : YMHSetting n 𝔤 V) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (A : Torus2 → OneFormVal 𝔤) {φ : Torus2 → 𝔤} {ψ : Torus2 → E}
    (hφ : Differentiable ℝ (φ ∘ torusProj)) (hψ : Differentiable ℝ (ψ ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    covD act A j (fun y => act (φ y) (ψ y)) x =
      act (covD S.bracket A j φ x) (ψ x) + act (φ x) (covD act A j ψ x) := by
  simp only [covD, covComm_torusPartial_act act hφ hψ, map_add, LinearMap.add_apply]
  rw [hact (A x j) (φ x) (ψ x)]
  abel

/-- Curvature commutator for any action (L1059 / intro curvature-commutator identity). -/
theorem covD_commutator_eq_act_curvature (S : YMHSetting n 𝔤 V) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (A : Torus2 → OneFormVal 𝔤)
    (hA : ∀ i, Differentiable ℝ ((fun y : Torus2 => A y i) ∘ torusProj))
    (f : Torus2 → E) (hf : ContDiff ℝ 2 (f ∘ torusProj)) (j k : Fin 2) (x : Torus2) :
    covD act A j (covD act A k f) x - covD act A k (covD act A j f) x =
      act (curvature S A x j k) (f x) := by
  have hfd := hf.differentiable (by norm_num)
  have hbr (i : Fin 2) : Differentiable ℝ ((fun y => act (A y i) (f y)) ∘ torusProj) :=
    (act.toContinuousBilinearMap.differentiable.comp (hA i)).clm_apply hfd
  have hexpand (i l : Fin 2) :
      covD act A i (covD act A l f) x =
        torusPartial i (torusPartial l f) x + act (torusPartial i (fun y => A y l) x) (f x) +
          act (A x l) (torusPartial i f x) + act (A x i) (covD act A l f x) := by
    conv_lhs => rw [covD]
    rw [show covD act A l f = torusPartial l f + fun y => act (A y l) (f y) from rfl,
      torusPartial_add_lift (differentiable_torusPartial_lift hf l) (hbr l),
      covComm_torusPartial_act act (hA l) hfd]
    simp only [add_assoc]
  rw [hexpand j k, hexpand k j, torusPartial_commute_lift hf j k]
  simp only [covD, curvature, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  rw [hact (A x j) (A x k) (f x)]
  abel

/-- Higgs-representation curvature commutator `[∇_j, ∇_k] Ψ = ρ_*(F_jk) Ψ`. -/
theorem covD_commutator_eq_ρStar_curvature (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤)
    (hA : ∀ i, Differentiable ℝ ((fun y : Torus2 => A y i) ∘ torusProj))
    (Ψ : Torus2 → V) (hΨ : ContDiff ℝ 2 (Ψ ∘ torusProj)) (j k : Fin 2) (x : Torus2) :
    let act : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] V := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
    covD act A j (covD act A k Ψ) x - covD act A k (covD act A j Ψ) x =
      S.ρStar (curvature S A x j k) (Ψ x) :=
  covD_commutator_eq_act_curvature S _ S.ρStar_act A hA Ψ hΨ j k x

/-! ### Laplacian commutator (L2745) -/

private theorem covComm_lap_step (S : YMHSetting n 𝔤 V) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (A : Torus2 → OneFormVal 𝔤) (hA : ∀ i, ContDiff ℝ 2 ((fun y => A y i) ∘ torusProj))
    (Ψ : Torus2 → E) (hΨ : ContDiff ℝ 3 (Ψ ∘ torusProj)) (j l : Fin 2) (x : Torus2) :
    covD act A l (covD act A l (covD act A j Ψ)) x =
      covD act A j (covD act A l (covD act A l Ψ)) x +
        (2 : ℝ) • act (curvature S A x l j) (covD act A l Ψ x) +
        act (covD S.bracket A l (fun y => curvature S A y l j) x) (Ψ x) := by
  have hA1 (i : Fin 2) : Differentiable ℝ ((fun y => A y i) ∘ torusProj) :=
    (hA i).differentiable (by norm_num)
  have hA1' (i : Fin 2) : ContDiff ℝ 1 ((fun y => A y i) ∘ torusProj) :=
    (hA i).of_le (by norm_num)
  have hΨ2 : ContDiff ℝ 2 (Ψ ∘ torusProj) := hΨ.of_le (by norm_num)
  have hΨd : Differentiable ℝ (Ψ ∘ torusProj) := hΨ.differentiable (by norm_num)
  have hDl2 : ContDiff ℝ 2 (covD act A l Ψ ∘ torusProj) :=
    covComm_contDiff_covD act (hA l) (by norm_num) hΨ
  have hf1 : Differentiable ℝ (covD act A j (covD act A l Ψ) ∘ torusProj) :=
    (covComm_contDiff_covD act (hA1' j) (by norm_num) hDl2).differentiable (by norm_num)
  have hF : Differentiable ℝ ((fun y => curvature S A y l j) ∘ torusProj) :=
    (covComm_contDiff_curvature S (m := 1) hA (by norm_num) l j).differentiable (by norm_num)
  have hf2 : Differentiable ℝ ((fun y => act (curvature S A y l j) (Ψ y)) ∘ torusProj) :=
    (act.toContinuousBilinearMap.differentiable.comp hF).clm_apply hΨd
  have hcomm1 : covD act A l (covD act A j Ψ) =
      fun y => covD act A j (covD act A l Ψ) y + act (curvature S A y l j) (Ψ y) :=
    funext fun y => sub_eq_iff_eq_add'.mp
      (covD_commutator_eq_act_curvature S act hact A hA1 Ψ hΨ2 l j y)
  rw [hcomm1, covComm_covD_add act A hf1 hf2, covD_act_apply S act hact A hF hΨd l x,
    sub_eq_iff_eq_add'.mp
      (covD_commutator_eq_act_curvature S act hact A hA1 (covD act A l Ψ) hDl2 l j x),
    two_smul]
  abel

/-- Commutator of the covariant Laplacian with `∇_{A,j}` (L2745), with the frozen
negative divergence: `[Δ_A, ∇_j] Ψ = −2 Σ_ℓ act(F_jℓ) ∇_ℓ Ψ − act((∇_A^* F_A)_j) Ψ`. -/
theorem covLap_covD_sub_covD_covLap (S : YMHSetting n 𝔤 V) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (A : Torus2 → OneFormVal 𝔤) (hA : ∀ i, ContDiff ℝ 2 ((fun y => A y i) ∘ torusProj))
    (Ψ : Torus2 → E) (hΨ : ContDiff ℝ 3 (Ψ ∘ torusProj)) (j : Fin 2) (x : Torus2) :
    covLap act A (covD act A j Ψ) x - covD act A j (covLap act A Ψ) x =
      -((2 : ℝ) • ∑ l : Fin 2, act (curvature S A x j l) (covD act A l Ψ x)) -
        act (covDivCurvature S A x j) (Ψ x) := by
  have hDD (l : Fin 2) : Differentiable ℝ (covD act A l (covD act A l Ψ) ∘ torusProj) :=
    (covComm_contDiff_covD act ((hA l).of_le (by norm_num) : ContDiff ℝ 1 _) (by norm_num)
      (covComm_contDiff_covD act (hA l) (by norm_num) hΨ)).differentiable (by norm_num)
  have hsplit : covLap act A Ψ =
      fun y => covD act A 0 (covD act A 0 Ψ) y + covD act A 1 (covD act A 1 Ψ) y := by
    funext y
    simp only [covLap, Fin.sum_univ_two]
  have hdiv : covDivCurvature S A x j =
      -∑ l : Fin 2, covD S.bracket A l (fun y => curvature S A y l j) x := rfl
  rw [hsplit, covComm_covD_add act A (hDD 0) (hDD 1), hdiv]
  simp only [covLap, Fin.sum_univ_two]
  rw [covComm_lap_step S act hact A hA Ψ hΨ j 0 x, covComm_lap_step S act hact A hA Ψ hΨ j 1 x,
    curvature_swap S A x 0 j, curvature_swap S A x 1 j]
  simp only [map_neg, map_add, LinearMap.neg_apply, LinearMap.add_apply, smul_add, smul_neg,
    two_smul]
  abel

/-! ### Temporal derivative and heat-operator commutator (L2747, L2762) -/

private theorem covComm_fderiv_space {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × (Fin 2 → ℝ) → F} {t : ℝ} {y : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f (t, y)) (v : Fin 2 → ℝ) :
    fderiv ℝ (fun z => f (t, z)) y v = fderiv ℝ f (t, y) (0, v) := by
  have hd := hf.hasFDerivAt.comp y
    ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y))
  change HasFDerivAt (fun z => f (t, z)) _ y at hd
  rw [hd.fderiv]
  simp

private theorem covComm_hasDerivAt_time {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × (Fin 2 → ℝ) → F} {t : ℝ} {y : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f (t, y)) :
    HasDerivAt (fun s => f (s, y)) (fderiv ℝ f (t, y) (1, 0)) t :=
  hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))

/-- Copy of `Curvature2d`'s private mixed-partial lemma, for a general target `E`. -/
private theorem covComm_mixed_partial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} {b : ℝ → Torus2 → E} {t : ℝ} (ht : t ∈ interior I)
    (hb : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => b q.1 (torusProj q.2)) (I ×ˢ univ))
    {d : Torus2 → E} (hd : ∀ x, HasDerivAt (fun s => b s x) (d x) t)
    (x : Torus2) (j : Fin 2) :
    HasDerivAt (fun s => torusPartial j (b s) x) (torusPartial j d x) t := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  let f : ℝ × (Fin 2 → ℝ) → E := fun q => b q.1 (torusProj q.2)
  let v : Fin 2 → ℝ := Pi.single j 1
  have hf (s : ℝ) (hs : s ∈ interior I) (z : Fin 2 → ℝ) : ContDiffAt ℝ 2 f (s, z) := by
    apply (hb.mono (prod_mono interior_subset (Subset.rfl))).contDiffAt
    exact (isOpen_interior.prod isOpen_univ).mem_nhds ⟨hs, mem_univ z⟩
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) (t, y) :=
    ((hf t ht y).fderiv_right_succ (n := 1)).differentiableAt (by simp)
  let e : ℝ × (Fin 2 → ℝ) := (1, 0)
  let w : ℝ × (Fin 2 → ℝ) := (0, v)
  have htime : HasDerivAt (fun s => fderiv ℝ f (s, y) w)
      (fderiv ℝ (fderiv ℝ f) (t, y) e w) t :=
    (ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp_hasDerivAt t
      (covComm_hasDerivAt_time hdf)
  have hspace : HasFDerivAt (fun z => fderiv ℝ f (t, z) e)
      (((ContinuousLinearMap.apply ℝ E e).comp (fderiv ℝ (fderiv ℝ f) (t, y))).comp
        (ContinuousLinearMap.inr ℝ ℝ (Fin 2 → ℝ))) y := by
    have hline := hasFDerivAt_prodMk_right (𝕜 := ℝ) t y
    exact (ContinuousLinearMap.apply ℝ E e).hasFDerivAt.comp y (hdf.hasFDerivAt.comp y hline)
  have heq (z : Fin 2 → ℝ) : (d ∘ torusProj) z = fderiv ℝ f (t, z) e :=
    (hd (torusProj z)).unique
      (covComm_hasDerivAt_time ((hf t ht z).differentiableAt (by simp)))
  have hdx : torusPartial j d (torusProj y) = fderiv ℝ (fderiv ℝ f) (t, y) w e := by
    have hdiff : DifferentiableAt ℝ (d ∘ torusProj) y := by
      rw [funext heq]
      exact hspace.differentiableAt
    rw [torusPartial_torusProj hdiff, funext heq, hspace.fderiv]
    rfl
  rw [hdx, (hf t ht y).isSymmSndFDerivAt (by simp) |>.eq w e]
  apply htime.congr_of_eventuallyEq
  filter_upwards [isOpen_interior.mem_nhds ht] with s hs
  have hdiff : DifferentiableAt ℝ f (s, y) := (hf s hs y).differentiableAt (by simp)
  have hslice : DifferentiableAt ℝ (b s ∘ torusProj) y :=
    (hdiff.hasFDerivAt.comp y
      ((hasFDerivAt_const s y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y))).differentiableAt
  exact (torusPartial_torusProj hslice j).trans (covComm_fderiv_space hdiff v)

/-- `[∂_t, ∇_{A,j}] Ψ = act(∂_t A_j) Ψ` (L2762), at interior times. -/
theorem hasDerivAt_covD_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {I : Set ℝ}
    {A : ℝ → Torus2 → OneFormVal 𝔤} {Ψ : ℝ → Torus2 → E} {t : ℝ} (ht : t ∈ interior I)
    (hΨ : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => Ψ q.1 (torusProj q.2)) (I ×ˢ univ))
    {dΨ : Torus2 → E} (hdΨ : ∀ y, HasDerivAt (fun s => Ψ s y) (dΨ y) t)
    (j : Fin 2) (x : Torus2) {dA : OneFormVal 𝔤} (hdA : HasDerivAt (fun s => A s x) dA t) :
    HasDerivAt (fun s => covD act (A s) j (Ψ s) x)
      (covD act (A t) j dΨ x + act (dA j) (Ψ t x)) t := by
  have hpart := covComm_mixed_partial ht hΨ hdΨ x j
  have hAj : HasDerivAt (fun s => A s x j) (dA j) t :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).hasFDerivAt.comp_hasDerivAt t hdA
  have hact : HasDerivAt (fun s => act (A s x j) (Ψ s x))
      (act (A t x j) (dΨ x) + act (dA j) (Ψ t x)) t := by
    let br := act.toContinuousBilinearMap
    have hleft := br.hasFDerivAt.comp t hAj.hasFDerivAt
    have h := (hleft.clm_apply (hdΨ x).hasFDerivAt).hasDerivAt
    simpa [br, Function.comp_apply] using h
  have hsum : HasDerivAt (fun s => covD act (A s) j (Ψ s) x)
      (torusPartial j dΨ x + (act (A t x j) (dΨ x) + act (dA j) (Ψ t x))) t :=
    hpart.add hact
  convert hsum using 1
  rw [covD, add_assoc]

/-- Heat-operator commutator (L2747) with the frozen negative divergence:
`∂_t(∇_j Ψ) = Δ_A ∇_j Ψ + ∇_j(∂_t Ψ − Δ_A Ψ)
  + 2 Σ_ℓ act(F_jℓ) ∇_ℓ Ψ + act(∂_t A_j) Ψ + act((∇_A^* F_A)_j) Ψ`. -/
theorem hasDerivAt_covD_heat_commutator (S : YMHSetting n 𝔤 V) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    {I : Set ℝ} {A : ℝ → Torus2 → OneFormVal 𝔤} {Ψ : ℝ → Torus2 → E} {t : ℝ}
    (ht : t ∈ interior I)
    (hΨ : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => Ψ q.1 (torusProj q.2)) (I ×ˢ univ))
    {dΨ : Torus2 → E} (hdΨ : ∀ y, HasDerivAt (fun s => Ψ s y) (dΨ y) t)
    (hAt : ∀ i, ContDiff ℝ 2 ((fun y => A t y i) ∘ torusProj))
    (hΨt : ContDiff ℝ 3 (Ψ t ∘ torusProj))
    (j : Fin 2) (x : Torus2) {dA : OneFormVal 𝔤} (hdA : HasDerivAt (fun s => A s x) dA t) :
    HasDerivAt (fun s => covD act (A s) j (Ψ s) x)
      (covLap act (A t) (covD act (A t) j (Ψ t)) x +
        (covD act (A t) j dΨ x - covD act (A t) j (covLap act (A t) (Ψ t)) x) +
        ((2 : ℝ) • ∑ l : Fin 2, act (curvature S (A t) x j l) (covD act (A t) l (Ψ t) x) +
          act (dA j) (Ψ t x) + act (covDivCurvature S (A t) x j) (Ψ t x))) t := by
  have hlap := covLap_covD_sub_covD_covLap S act hact (A t) hAt (Ψ t) hΨt j x
  rw [sub_eq_iff_eq_add] at hlap
  convert hasDerivAt_covD_time act ht hΨ hdΨ j x hdA using 1
  rw [hlap]
  abel

end YangMillsGlobal

end
