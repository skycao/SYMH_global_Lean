/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.DeTurck.Nonlinear
public import YangMillsGlobal.YMFlow.DeTurck.TimeConvolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Operator.Banach

/-! # Smooth local dependence of the mild DeTurck fixed point -/

public section

open Set Filter
open scoped Topology NNReal

namespace YangMillsGlobal

noncomputable section

local instance deturckPersistenceMapGroup {I E : Type*} [TopologicalSpace I] [CompactSpace I]
    [NormedAddCommGroup E] : NormedAddCommGroup C(I, E) := inferInstance
local instance deturckPersistenceMapSpace {I E : Type*} [TopologicalSpace I] [CompactSpace I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] : NormedSpace ℝ C(I, E) := inferInstance

@[expose] def persistenceLiftBilinearLinear {I E F G : Type*}
    [TopologicalSpace I] [CompactSpace I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) : C(I, E) →ₗ[ℝ] C(I, F) →ₗ[ℝ] C(I, G) :=
  LinearMap.mk₂ ℝ
    (fun f g => ⟨fun t => B (f t) (g t),
      (B.continuous.comp f.continuous).clm_apply g.continuous⟩)
    (by intros; ext t; simp [map_add, add_apply])
    (by intros; ext t; simp)
    (by intros; ext t; simp)
    (by intros; ext t; simp)

theorem persistenceLiftBilinear_bound {I E F G : Type*}
    [TopologicalSpace I] [CompactSpace I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) (f : C(I, E)) (g : C(I, F)) :
    ‖persistenceLiftBilinearLinear B f g‖ ≤ ‖B‖ * ‖f‖ * ‖g‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  change ‖B (f t) (g t)‖ ≤ _
  exact (B.le_opNorm₂ (f t) (g t)).trans (by
    gcongr <;> apply ContinuousMap.norm_coe_le_norm)

/-- A bounded bilinear map acts pointwise on compact time paths. -/
@[expose] def persistenceLiftBilinear {I E F G : Type*}
    [TopologicalSpace I] [CompactSpace I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) : C(I, E) →L[ℝ] C(I, F) →L[ℝ] C(I, G) :=
  (persistenceLiftBilinearLinear (I := I) B).mkContinuous₂ ‖B‖
    (fun f g => persistenceLiftBilinear_bound (I := I) (E := E) (F := F) (G := G) B f g)

@[simp] theorem persistenceLiftBilinear_apply {I E F G : Type*}
    [TopologicalSpace I] [CompactSpace I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) (f : C(I, E)) (g : C(I, F)) (t : I) :
    persistenceLiftBilinear B f g t = B (f t) (g t) := rfl

private theorem persistence_norm_comp_sub_le {I X Y : Type*}
    [TopologicalSpace I] [CompactSpace I]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (N : C(X, Y)) {R L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ v w, ‖v‖ ≤ R → ‖w‖ ≤ R → ‖N v - N w‖ ≤ L * ‖v - w‖)
    {u v : C(I, X)} (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖N.comp u - N.comp v‖ ≤ L * ‖u - v‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg hL (norm_nonneg _))).2
  intro t
  exact (hLip (u t) (v t) ((u.norm_coe_le_norm t).trans hu)
    ((v.norm_coe_le_norm t).trans hv)).trans
      (mul_le_mul_of_nonneg_left ((u - v).norm_coe_le_norm t) hL)

@[expose] def persistencePathCubic {I X Y : Type*}
    [TopologicalSpace I] [CompactSpace I]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (C : X →L[ℝ] X →L[ℝ] X →L[ℝ] Y) :
    C(I, X) →L[ℝ] C(I, X) →L[ℝ] C(I, X) →L[ℝ] C(I, Y) :=
  nonlinearPost₂ (persistenceLiftBilinear
    (ContinuousLinearMap.apply ℝ (E' := X) Y).flip) (persistenceLiftBilinear C)

private theorem persistence_statePolynomial_sub_le {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Q : X →L[ℝ] X →L[ℝ] Y) (C : X →L[ℝ] X →L[ℝ] X →L[ℝ] Y)
    {R : ℝ} (hR : 0 ≤ R) {a b : X} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) :
    ‖(Q a a + C a a a) - (Q b b + C b b b)‖ ≤
      (2 * ‖Q‖ * R + 3 * ‖C‖ * R ^ 2) * ‖a - b‖ := by
  have hQ : ‖Q a a - Q b b‖ ≤ 2 * ‖Q‖ * R * ‖a - b‖ := by
    have heq : Q a a - Q b b = Q (a - b) a + Q b (a - b) := by
      simp only [map_sub, sub_apply]
      abel
    rw [heq]
    calc
      _ ≤ ‖Q (a - b) a‖ + ‖Q b (a - b)‖ := norm_add_le _ _
      _ ≤ ‖Q‖ * ‖a - b‖ * R + ‖Q‖ * R * ‖a - b‖ := by
        apply add_le_add
        · exact (Q.le_opNorm₂ _ _).trans (by gcongr)
        · exact (Q.le_opNorm₂ _ _).trans (by gcongr)
      _ = _ := by ring
  have hn (x y z : X) : ‖C x y z‖ ≤ ‖C‖ * ‖x‖ * ‖y‖ * ‖z‖ := by
    exact ((C x).le_opNorm₂ y z).trans (by gcongr; exact C.le_opNorm x)
  have hC : ‖C a a a - C b b b‖ ≤ 3 * ‖C‖ * R ^ 2 * ‖a - b‖ := by
    have heq : C a a a - C b b b =
        C (a - b) a a + C b (a - b) a + C b b (a - b) := by
      simp only [map_sub, sub_apply]
      abel
    rw [heq]
    calc
      _ ≤ ‖C (a - b) a a‖ + ‖C b (a - b) a‖ + ‖C b b (a - b)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ‖C‖ * ‖a - b‖ * R * R + ‖C‖ * R * ‖a - b‖ * R +
          ‖C‖ * R * R * ‖a - b‖ := by
        apply add_le_add
        · apply add_le_add
          · exact (hn _ _ _).trans (by gcongr)
          · exact (hn _ _ _).trans (by gcongr)
        · exact (hn _ _ _).trans (by gcongr)
      _ = _ := by ring
  have heq : (Q a a + C a a a) - (Q b b + C b b b) =
      (Q a a - Q b b) + (C a a a - C b b b) := by abel
  rw [heq]
  exact (norm_add_le _ _).trans ((add_le_add hQ hC).trans_eq (by ring))

private theorem persistence_pathPolynomial_sub_le {I X Y : Type*}
    [TopologicalSpace I] [CompactSpace I]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Q : X →L[ℝ] X →L[ℝ] Y) (C : X →L[ℝ] X →L[ℝ] X →L[ℝ] Y)
    {R : ℝ} (hR : 0 ≤ R) {u v : C(I, X)} (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖(persistenceLiftBilinear Q u u + persistencePathCubic C u u u) -
      (persistenceLiftBilinear Q v v + persistencePathCubic C v v v)‖ ≤
      (2 * ‖Q‖ * R + 3 * ‖C‖ * R ^ 2) * ‖u - v‖ := by
  let N : C(X, Y) := ⟨fun x => Q x x + C x x x,
    (Q.continuous.clm_apply continuous_id).add
      ((C.continuous.clm_apply continuous_id).clm_apply continuous_id)⟩
  have heq (w : C(I, X)) :
      persistenceLiftBilinear Q w w + persistencePathCubic C w w w = N.comp w := by
    apply ContinuousMap.ext
    intro t
    rfl
  rw [heq u, heq v]
  exact persistence_norm_comp_sub_le N (R := R)
    (L := 2 * ‖Q‖ * R + 3 * ‖C‖ * R ^ 2) (by positivity)
    (fun a b ha hb => persistence_statePolynomial_sub_le Q C hR ha hb) hu hv

private theorem persistence_fixedPoint_unique {P Q : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (N : P → Q) (K : Q →L[ℝ] P) {R L : ℝ}
    (hLip : ∀ v w, ‖v‖ ≤ R → ‖w‖ ≤ R → ‖N v - N w‖ ≤ L * ‖v - w‖)
    {a u v : P} (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R)
    (hufix : u = a + K (N u)) (hvfix : v = a + K (N v)) (hsmall : ‖K‖ * L < 1) :
    u = v := by
  have heq : u - v = K (N u - N v) := by
    calc
      _ = (a + K (N u)) - (a + K (N v)) := congrArg₂ (· - ·) hufix hvfix
      _ = _ := by rw [map_sub]; abel
  have hh : ‖u - v‖ ≤ (‖K‖ * L) * ‖u - v‖ := by
    calc
      _ = ‖K (N u - N v)‖ := congrArg norm heq
      _ ≤ ‖K‖ * ‖N u - N v‖ := K.le_opNorm _
      _ ≤ ‖K‖ * (L * ‖u - v‖) := mul_le_mul_of_nonneg_left (hLip u v hu hv) (norm_nonneg K)
      _ = _ := (mul_assoc ..).symm
  have hz : ‖u - v‖ = 0 := by
    apply le_antisymm _ (norm_nonneg _)
    by_contra hn
    have hd : 0 < ‖u - v‖ := lt_of_not_ge hn
    have hlt := mul_lt_mul_of_pos_right hsmall hd
    rw [one_mul] at hlt
    exact (not_lt_of_ge hh) hlt
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

private theorem persistence_local_branch {P Q : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (N : P → Q) (hN : ContDiff ℝ (⊤ : ℕ∞) N) (K : Q →L[ℝ] P)
    {a u : P} {R L : ℝ} (hL : 0 ≤ L) (hu : ‖u‖ < R)
    (hLip : ∀ v w, ‖v‖ ≤ R → ‖w‖ ≤ R → ‖N v - N w‖ ≤ L * ‖v - w‖)
    (hfix : u = a + K (N u)) (hsmall : ‖K‖ * L < 1) :
    ∃ ψ : P → P, ContDiffAt ℝ (⊤ : ℕ∞) ψ a ∧ ψ a = u ∧
      (∀ᶠ a' in 𝓝 a, ψ a' = a' + K (N (ψ a')) ∧ ‖ψ a'‖ < R) ∧
      (∀ᶠ p in 𝓝 (a, u), (p.2 = p.1 + K (N p.2)) ↔ ψ p.1 = p.2) := by
  let F : P × P → P := fun p => p.2 - p.1 - K (N p.2)
  have hF : ContDiffAt ℝ (⊤ : ℕ∞) F (a, u) :=
    ((contDiff_snd.sub contDiff_fst).sub (K.contDiff.comp (hN.comp contDiff_snd))).contDiffAt
  have hnb : {v : P | ‖v‖ ≤ R} ∈ 𝓝 u := by
    apply Filter.mem_of_superset ((isOpen_lt continuous_norm continuous_const).mem_nhds hu)
    intro v hv
    exact le_of_lt hv
  have hDN : ‖fderiv ℝ N u‖ ≤ L := by
    apply norm_fderiv_le_of_lip' ℝ hL
    filter_upwards [hnb] with v hv
    exact hLip v u hv (le_of_lt hu)
  have hnorm : ‖K.comp (fderiv ℝ N u)‖ < 1 :=
    lt_of_le_of_lt ((K.opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_left hDN (norm_nonneg K))) hsmall
  have hdN : HasFDerivAt N (fderiv ℝ N u) u := (hN.differentiable (by simp) u).hasFDerivAt
  have hdNs : HasFDerivAt (fun p : P × P => N p.2)
      ((fderiv ℝ N u).comp (ContinuousLinearMap.snd ℝ P P)) (a, u) := by
    have h := hdN.comp (a, u) (ContinuousLinearMap.snd ℝ P P).hasFDerivAt
    change HasFDerivAt (fun p : P × P => N p.2) _ (a, u) at h
    exact h
  have hd : HasFDerivAt F
      ((ContinuousLinearMap.snd ℝ P P) - (ContinuousLinearMap.fst ℝ P P) -
        K.comp ((fderiv ℝ N u).comp (ContinuousLinearMap.snd ℝ P P))) (a, u) := by
    have h := ((ContinuousLinearMap.snd ℝ P P).hasFDerivAt.sub
      (ContinuousLinearMap.fst ℝ P P).hasFDerivAt).sub (K.hasFDerivAt.comp (a, u) hdNs)
    change HasFDerivAt F _ (a, u) at h
    exact h
  have hrest : (fderiv ℝ F (a, u)).comp (ContinuousLinearMap.inr ℝ P P) =
      1 - K.comp (fderiv ℝ N u) := by
    rw [hd.fderiv]
    apply ContinuousLinearMap.ext
    intro v
    change v - 0 - K (fderiv ℝ N u v) = v - K (fderiv ℝ N u v)
    rw [sub_zero]
  obtain ⟨w, hw⟩ := isUnit_one_sub_of_norm_lt_one hnorm
  have hinv : ((fderiv ℝ F (a, u)).comp (ContinuousLinearMap.inr ℝ P P)).IsInvertible := by
    rw [hrest]
    exact ⟨ContinuousLinearEquiv.unitsEquiv ℝ P w, hw⟩
  let ψ := hF.implicitFunction (by simp) hinv
  have hψ : ContDiffAt ℝ (⊤ : ℕ∞) ψ a := hF.contDiffAt_implicitFunction (by simp) hinv
  have hbase : ψ a = u := hF.implicitFunction_apply_self (by simp) hinv
  have hzero : F (a, u) = 0 := by
    change u - a - K (N u) = 0
    have hh : u - (a + K (N u)) = 0 := sub_eq_zero.mpr hfix
    simpa only [sub_add_eq_sub_sub] using hh
  have heq : ∀ᶠ a' in 𝓝 a, ψ a' = a' + K (N (ψ a')) := by
    filter_upwards [hF.eventually_apply_implicitFunction (by simp) hinv] with a' ha'
    have hz : ψ a' - a' - K (N (ψ a')) = 0 := ha'.trans hzero
    apply sub_eq_zero.mp
    simpa only [sub_add_eq_sub_sub] using hz
  have hslack : ∀ᶠ a' in 𝓝 a, ‖ψ a'‖ < R :=
    hψ.continuousAt.norm.eventually (gt_mem_nhds (by simpa only [hbase] using hu))
  refine ⟨ψ, hψ, hbase, heq.and hslack, ?_⟩
  filter_upwards [hF.eventually_apply_eq_iff_implicitFunction (by simp) hinv] with p hp
  have hiff : F p = F (a, u) ↔ p.2 = p.1 + K (N p.2) := by
    rw [hzero]
    change p.2 - p.1 - K (N p.2) = 0 ↔ _
    rw [← sub_add_eq_sub_sub, sub_eq_zero]
  exact hiff.symm.trans hp

private theorem persistence_growth_nonneg (q c R : ℝ) (hq : 0 ≤ q) (hc : 0 ≤ c) (hR : 0 ≤ R) :
    0 ≤ 2 * q * R + 3 * c * R ^ 2 := by positivity

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local instance deturckPersistenceJetGroup :
    NormedAddCommGroup (torusC1Submodule (OneFormVal 𝔤)) := inferInstance
local instance deturckPersistenceJetSpace :
    NormedSpace ℝ (torusC1Submodule (OneFormVal 𝔤)) := inferInstance
local instance deturckPersistenceFieldGroup :
    NormedAddCommGroup C(Torus2, OneFormVal 𝔤) := inferInstance
local instance deturckPersistenceFieldSpace :
    NormedSpace ℝ C(Torus2, OneFormVal 𝔤) := inferInstance

/-- Continuous time paths in the periodic C¹ connection space. -/
abbrev DeTurckPath (T : ℝ) (𝔤 : Type*)
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] :=
  C(Icc 0 T, torusC1Submodule (OneFormVal 𝔤))

/-- Continuous time paths in the space of continuous connection fields. -/
abbrev DeTurckForcingPath (T : ℝ) (𝔤 : Type*)
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] :=
  C(Icc 0 T, C(Torus2, OneFormVal 𝔤))

local instance deturckPersistencePathGroup (T : ℝ) :
    NormedAddCommGroup (DeTurckPath T 𝔤) := inferInstance
local instance deturckPersistencePathSpace (T : ℝ) :
    NormedSpace ℝ (DeTurckPath T 𝔤) := inferInstance
local instance deturckPersistenceForcingGroup (T : ℝ) :
    NormedAddCommGroup (DeTurckForcingPath T 𝔤) := inferInstance
local instance deturckPersistenceForcingSpace (T : ℝ) :
    NormedSpace ℝ (DeTurckForcingPath T 𝔤) := inferInstance
local instance deturckPersistencePathComplete (T : ℝ) :
    CompleteSpace (DeTurckPath T 𝔤) := inferInstance

@[expose] def deturckPathQuadratic (S : YMHSetting n 𝔤 V) (T : ℝ) :
    DeTurckPath T 𝔤 →L[ℝ] DeTurckPath T 𝔤 →L[ℝ] DeTurckForcingPath T 𝔤 :=
  persistenceLiftBilinear (deturckQuadratic S)

@[expose] def deturckPathCubic (S : YMHSetting n 𝔤 V) (T : ℝ) :
    DeTurckPath T 𝔤 →L[ℝ] DeTurckPath T 𝔤 →L[ℝ]
      DeTurckPath T 𝔤 →L[ℝ] DeTurckForcingPath T 𝔤 :=
  persistencePathCubic (deturckCubic S)

/-- The actual polynomial, applied to the state at each time. -/
@[expose] def deturckPathNonlinear (S : YMHSetting n 𝔤 V) (T : ℝ)
    (u : DeTurckPath T 𝔤) : DeTurckForcingPath T 𝔤 :=
  deturckPathQuadratic S T u u + deturckPathCubic S T u u u

@[simp] theorem deturckPathNonlinear_apply (S : YMHSetting n 𝔤 V) (T : ℝ)
    (u : DeTurckPath T 𝔤) (t : Icc 0 T) :
    deturckPathNonlinear S T u t = deturckNonlinearC1 S (u t) := rfl

theorem contDiff_deturckPathNonlinear (S : YMHSetting n 𝔤 V) (T : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (deturckPathNonlinear S T) := by
  exact ((deturckPathQuadratic S T).contDiff.clm_apply contDiff_id).add
    (((deturckPathCubic S T).contDiff.clm_apply contDiff_id).clm_apply contDiff_id)

theorem norm_deturckPathNonlinear_sub_le (S : YMHSetting n 𝔤 V) (T : ℝ)
    {R : ℝ} (hR : 0 ≤ R) {u v : DeTurckPath T 𝔤} (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖deturckPathNonlinear S T u - deturckPathNonlinear S T v‖ ≤
      (2 * ‖deturckQuadratic S‖ * R + 3 * ‖deturckCubic S‖ * R ^ 2) * ‖u - v‖ :=
  persistence_pathPolynomial_sub_le (deturckQuadratic S) (deturckCubic S) hR hu hv

/-- The actual mild equation, with the free path as its first parameter. -/
@[expose] def deturckMildResidual (S : YMHSetting n 𝔤 V) (T : ℝ)
    (K : DeTurckForcingPath T 𝔤 →L[ℝ] DeTurckPath T 𝔤)
    (p : DeTurckPath T 𝔤 × DeTurckPath T 𝔤) : DeTurckPath T 𝔤 :=
  p.2 - p.1 - K (deturckPathNonlinear S T p.2)

theorem contDiff_deturckMildResidual (S : YMHSetting n 𝔤 V) (T : ℝ)
    (K : DeTurckForcingPath T 𝔤 →L[ℝ] DeTurckPath T 𝔤) :
    ContDiff ℝ (⊤ : ℕ∞) (deturckMildResidual S T K) := by
  exact (contDiff_snd.sub contDiff_fst).sub
    (K.contDiff.comp ((contDiff_deturckPathNonlinear S T).comp contDiff_snd))

theorem deturckMild_unique_in_ball (S : YMHSetting n 𝔤 V) (T : ℝ)
    (K : DeTurckForcingPath T 𝔤 →L[ℝ] DeTurckPath T 𝔤)
    {a u v : DeTurckPath T 𝔤} {R : ℝ} (hR : 0 ≤ R)
    (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R)
    (hufix : u = a + K (deturckPathNonlinear S T u))
    (hvfix : v = a + K (deturckPathNonlinear S T v))
    (hsmall : ‖K‖ * (2 * ‖deturckQuadratic S‖ * R + 3 * ‖deturckCubic S‖ * R ^ 2) < 1) :
    u = v :=
  persistence_fixedPoint_unique (deturckPathNonlinear S T) K
    (R := R) (L := 2 * ‖deturckQuadratic S‖ * R + 3 * ‖deturckCubic S‖ * R ^ 2)
    (fun _v _w hv hw => norm_deturckPathNonlinear_sub_le S T hR hv hw)
    hu hv hufix hvfix hsmall

/-- A mild fixed point strictly inside a contraction ball has a smooth local
branch in the free path. The last clause identifies every sufficiently nearby
fixed point with this branch, which applies in particular to small translations. -/
theorem deturckMild_local_branch (S : YMHSetting n 𝔤 V) (T : ℝ)
    (K : DeTurckForcingPath T 𝔤 →L[ℝ] DeTurckPath T 𝔤)
    {a u : DeTurckPath T 𝔤} {R : ℝ} (hR : 0 ≤ R) (hu : ‖u‖ < R)
    (hfix : u = a + K (deturckPathNonlinear S T u))
    (hsmall : ‖K‖ * (2 * ‖deturckQuadratic S‖ * R + 3 * ‖deturckCubic S‖ * R ^ 2) < 1) :
    ∃ ψ : DeTurckPath T 𝔤 → DeTurckPath T 𝔤,
      ContDiffAt ℝ (⊤ : ℕ∞) ψ a ∧ ψ a = u ∧
      (∀ᶠ a' in 𝓝 a, ψ a' = a' + K (deturckPathNonlinear S T (ψ a')) ∧ ‖ψ a'‖ < R) ∧
      (∀ᶠ p in 𝓝 (a, u),
        (p.2 = p.1 + K (deturckPathNonlinear S T p.2)) ↔ ψ p.1 = p.2) :=
  persistence_local_branch (deturckPathNonlinear S T) (contDiff_deturckPathNonlinear S T) K
    (R := R) (L := 2 * ‖deturckQuadratic S‖ * R + 3 * ‖deturckCubic S‖ * R ^ 2)
    (persistence_growth_nonneg _ _ _ (norm_nonneg _) (norm_nonneg _) hR)
    hu (fun _v _w hv hw => norm_deturckPathNonlinear_sub_le S T hR hv hw)
    hfix hsmall

/-- The smooth branch is the Picard fixed point for every nearby free path:
strict contraction identifies it with all fixed points in the original ball. -/
theorem deturckMild_local_branch_in_ball (S : YMHSetting n 𝔤 V) (T : ℝ)
    (K : DeTurckForcingPath T 𝔤 →L[ℝ] DeTurckPath T 𝔤)
    {a u : DeTurckPath T 𝔤} {R : ℝ} (hR : 0 ≤ R) (hu : ‖u‖ < R)
    (hfix : u = a + K (deturckPathNonlinear S T u))
    (hsmall : ‖K‖ * (2 * ‖deturckQuadratic S‖ * R + 3 * ‖deturckCubic S‖ * R ^ 2) < 1) :
    ∃ ψ : DeTurckPath T 𝔤 → DeTurckPath T 𝔤,
      ContDiffAt ℝ (⊤ : ℕ∞) ψ a ∧ ψ a = u ∧
      ∀ᶠ a' in 𝓝 a, ψ a' = a' + K (deturckPathNonlinear S T (ψ a')) ∧ ‖ψ a'‖ < R ∧
        ∀ v : DeTurckPath T 𝔤, ‖v‖ ≤ R →
          v = a' + K (deturckPathNonlinear S T v) → v = ψ a' := by
  obtain ⟨ψ, hψ, hbase, hlocal, _⟩ := deturckMild_local_branch S T K hR hu hfix hsmall
  refine ⟨ψ, hψ, hbase, ?_⟩
  filter_upwards [hlocal] with a' ha'
  refine ⟨ha'.1, ha'.2, ?_⟩
  intro v hv hvfix
  exact deturckMild_unique_in_ball S T K hR hv (le_of_lt ha'.2) hvfix ha'.1 hsmall

/-- Apply the preceding local branch to the actual integrable heat-kernel time
convolution. Its L¹ operator bound supplies the contraction smallness. -/
theorem deturckDuhamel_local_branch (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 ≤ T)
    (K : ℝ → C(Torus2, OneFormVal 𝔤) →L[ℝ] torusC1Submodule (OneFormVal 𝔤))
    (hK : MeasureTheory.IntegrableOn K (Ioc 0 T))
    {a u : DeTurckPath T 𝔤} {R : ℝ} (hR : 0 ≤ R) (hu : ‖u‖ < R)
    (hfix : u = a + duhamelTimeConvolution hT K hK (deturckPathNonlinear S T u))
    (hsmall : (∫ s in Ioc 0 T, ‖K s‖) *
      (2 * ‖deturckQuadratic S‖ * R + 3 * ‖deturckCubic S‖ * R ^ 2) < 1) :
    ∃ ψ : DeTurckPath T 𝔤 → DeTurckPath T 𝔤,
      ContDiffAt ℝ (⊤ : ℕ∞) ψ a ∧ ψ a = u ∧
      ∀ᶠ a' in 𝓝 a,
        ψ a' = a' + duhamelTimeConvolution hT K hK (deturckPathNonlinear S T (ψ a')) ∧
        ‖ψ a'‖ < R ∧ ∀ v : DeTurckPath T 𝔤, ‖v‖ ≤ R →
          v = a' + duhamelTimeConvolution hT K hK (deturckPathNonlinear S T v) → v = ψ a' := by
  have hL : 0 ≤ 2 * ‖deturckQuadratic S‖ * R + 3 * ‖deturckCubic S‖ * R ^ 2 :=
    persistence_growth_nonneg _ _ _ (norm_nonneg _) (norm_nonneg _) hR
  have hfix' : u = a + duhamelTimeCLM hT K hK (deturckPathNonlinear S T u) := by
    simpa only [duhamelTimeCLM_apply] using hfix
  simpa only [duhamelTimeCLM_apply] using
    deturckMild_local_branch_in_ball S T (duhamelTimeCLM hT K hK) hR hu hfix'
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (norm_duhamelTimeCLM_le hT K hK) hL) hsmall)

end

end YangMillsGlobal

end
