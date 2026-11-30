/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.RoughBackgroundCovariantForcedHessian
public import YangMillsGlobal.YMFlow.RoughBackgroundWeightedForce

import YangMillsGlobal.YMFlow.RoughBackgroundCovariantLateHessian
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.HigherCovariantCommutation
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! # Terminal energy for the twice differentiated forced covariant heat equation -/

public section

open MeasureTheory Set
open scoped ContDiff Interval Topology

namespace YangMillsGlobal

section ForceNorms

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Each divergence flux in the Hessian equation is an isometric
insertion of the first covariant derivative of the original force. -/
theorem norm_covariantHessianForceFlux_eq (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔤) (G : Torus2 → OneFormVal E) (d : Fin 2) (x : Torus2) :
    ‖covariantHessianForceFlux act A G d x‖ = ‖covariantGradientOneForm act A G x‖ := by
  rw [PiLp.norm_eq_of_L2 (covariantHessianForceFlux act A G d x),
    PiLp.norm_eq_of_L2 (covariantGradientOneForm act A G x)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [PiLp.norm_sq_eq_of_L2 _ (covariantHessianForceFlux act A G d x i),
    PiLp.norm_sq_eq_of_L2 _ (covariantGradientOneForm act A G x i)]
  apply Finset.sum_congr rfl
  intro j _
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [covariantHessianForceFlux, covariantGradientOneForm, covariantGradient,
    PiLp.toLp_apply]
  rw [Finset.sum_eq_single d]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

variable {n : ℕ} {V : Type*} [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem norm_covariantGradientOneForm_force_eq (S : YMHSetting n 𝔤 V)
    (A u : Torus2 → OneFormVal 𝔤) (x : Torus2) :
    ‖covariantGradientOneForm S.bracket A (backgroundDeturckForce S A u) x‖ =
      ‖backgroundDeturckForceGradient S A u x‖ := by
  rw [PiLp.norm_eq_of_L2 (covariantGradientOneForm S.bracket A (backgroundDeturckForce S A u) x),
    PiLp.norm_eq_of_L2 (backgroundDeturckForceGradient S A u x)]
  congr 1
  simp_rw [PiLp.norm_sq_eq_of_L2]
  simp only [covariantGradientOneForm, covariantGradient, backgroundDeturckForceGradient,
    covDOneForm, PiLp.toLp_apply]
  exact Finset.sum_comm

/-- The exact flux norm in the background comparison is the first
covariant force norm used by the weighted N₂ quantity. -/
theorem norm_covariantHessianForceFlux_background_eq (S : YMHSetting n 𝔤 V)
    (A u : Torus2 → OneFormVal 𝔤) (d : Fin 2) (x : Torus2) :
    ‖covariantHessianForceFlux S.bracket A (backgroundDeturckForce S A u) d x‖ =
      ‖backgroundDeturckForceGradient S A u x‖ :=
  (norm_covariantHessianForceFlux_eq S.bracket A _ d x).trans
    (norm_covariantGradientOneForm_force_eq S A u x)

private theorem norm_euclideanPair_le_of_bounds {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F]
    (v : OneFormVal F) {m : ℝ} (hm : 0 ≤ m) (h : ∀ j, ‖v j‖ ≤ m) :
    ‖v‖ ≤ 2 * m := by
  rw [PiLp.norm_eq_of_L2, Real.sqrt_le_left (mul_nonneg (by norm_num) hm), Fin.sum_univ_two]
  have h₀ := pow_le_pow_left₀ (norm_nonneg (v 0)) (h 0) 2
  have h₁ := pow_le_pow_left₀ (norm_nonneg (v 1)) (h 1) 2
  nlinarith only [h₀, h₁, sq_nonneg m]

variable [FiniteDimensional ℝ E]

private theorem norm_curvatureContraction_le_of_bounds
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (f : Fin 2 → 𝔤) (v : Fin 2 → E)
    {m r : ℝ} (hm : 0 ≤ m) (hF : ∀ l, ‖f l‖ ≤ m) (hv : ∀ l, ‖v l‖ ≤ r) :
    ‖curvatureContraction act f v‖ ≤ 4 * ‖act.toContinuousBilinearMap‖ * m * r := by
  have h (j : Fin 2) : ‖act (f j) (v j)‖ ≤ ‖act.toContinuousBilinearMap‖ * m * r :=
    (act.toContinuousBilinearMap.le_opNorm₂ (f j) (v j)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hF j) (ContinuousLinearMap.opNorm_nonneg _)) (hv j)
        (norm_nonneg _) (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) hm))
  rw [curvatureContraction, Fin.sum_univ_two, norm_smul, Real.norm_of_nonneg (by norm_num)]
  calc
    _ ≤ 2 * (‖act (f 0) (v 0)‖ + ‖act (f 1) (v 1)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ ≤ 2 * (‖act.toContinuousBilinearMap‖ * m * r + ‖act.toContinuousBilinearMap‖ * m * r) :=
      mul_le_mul_of_nonneg_left (add_le_add (h 0) (h 1)) (by norm_num)
    _ = _ := by ring

/-- The lower-order force in the Hessian equation contains only the
first two curvature derivatives and the first jet of the evolved field. -/
theorem norm_covariantHessianCurvatureForce_le (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤)
    (u : Torus2 → OneFormVal E) (x : Torus2) {m₁ m₂ : ℝ}
    (hF₁ : ∀ i j d : Fin 2, ‖covD S.bracket A d (fun y => curvature S A y i j) x‖ ≤ m₁)
    (hF₂ : ∀ i j d e : Fin 2, ‖covD S.bracket A e
      (covD S.bracket A d (fun y => curvature S A y i j)) x‖ ≤ m₂) :
    ‖covariantHessianCurvatureForce S act A u x‖ ≤ 32 * ‖act.toContinuousBilinearMap‖ *
      (3 * m₁ * ‖covariantGradientOneForm act A u x‖ + m₂ * ‖u x‖) := by
  let D := covariantGradientOneForm act A u x
  let L := ‖act.toContinuousBilinearMap‖
  let M := 4 * L * (3 * m₁ * ‖D‖ + m₂ * ‖u x‖)
  have h₁ := (norm_nonneg _).trans (hF₁ 0 1 0)
  have h₂ := (norm_nonneg _).trans (hF₂ 0 1 0 0)
  have hM : 0 ≤ M := by dsimp only [M, L]; positivity
  have hD (i j : Fin 2) : ‖D i j‖ ≤ ‖D‖ :=
    (PiLp.norm_apply_le (D i) j).trans (PiLp.norm_apply_le D i)
  have hv (i : Fin 2) : ‖u x i‖ ≤ ‖u x‖ := PiLp.norm_apply_le (u x) i
  have hCoord (i j k : Fin 2) : ‖covariantHessianCurvatureForce S act A u x i j k‖ ≤ M := by
    let DF (q l d : Fin 2) := covD S.bracket A d (fun y => curvature S A y q l)
    let A₁ := curvatureContraction act (fun l => DF j l k x) (fun l => D i l)
    let A₂ := curvatureContraction act (fun l => DF i l k x) (fun l => D l j)
    let A₃ := curvatureContraction act (fun l => DF i l j x) (fun l => D l k)
    let A₄ := curvatureContraction act (fun l => covD S.bracket A k (DF i l j) x) (fun l => u x l)
    change ‖A₁ + A₂ + A₃ + A₄‖ ≤ M
    have hA₁ : ‖A₁‖ ≤ 4 * L * m₁ * ‖D‖ :=
      norm_curvatureContraction_le_of_bounds act _ _ h₁ (fun l => hF₁ j l k) (hD i)
    have hA₂ : ‖A₂‖ ≤ 4 * L * m₁ * ‖D‖ :=
      norm_curvatureContraction_le_of_bounds act _ _ h₁ (fun l => hF₁ i l k) (fun l => hD l j)
    have hA₃ : ‖A₃‖ ≤ 4 * L * m₁ * ‖D‖ :=
      norm_curvatureContraction_le_of_bounds act _ _ h₁ (fun l => hF₁ i l j) (fun l => hD l k)
    have hA₄ : ‖A₄‖ ≤ 4 * L * m₂ * ‖u x‖ :=
      norm_curvatureContraction_le_of_bounds act _ _ h₂ (fun l => hF₂ i l j k) hv
    have hSum : ‖A₁ + A₂ + A₃‖ ≤ ‖A₁‖ + ‖A₂‖ + ‖A₃‖ :=
      (norm_add_le (A₁ + A₂) A₃).trans (add_le_add (norm_add_le A₁ A₂) le_rfl)
    calc
      _ ≤ ‖A₁‖ + ‖A₂‖ + ‖A₃‖ + ‖A₄‖ :=
        (norm_add_le (A₁ + A₂ + A₃) A₄).trans (add_le_add hSum le_rfl)
      _ ≤ _ := by
        dsimp only [M]
        linarith only [hA₁, hA₂, hA₃, hA₄,
          show 4 * L * (3 * m₁ * ‖D‖ + m₂ * ‖u x‖) =
            4 * L * m₁ * ‖D‖ + 4 * L * m₁ * ‖D‖ +
            4 * L * m₁ * ‖D‖ + 4 * L * m₂ * ‖u x‖ by ring]
  calc
    _ ≤ 2 * (2 * (2 * M)) := norm_euclideanPair_le_of_bounds _ (by positivity) fun i =>
      norm_euclideanPair_le_of_bounds _ (by positivity) fun j =>
        norm_euclideanPair_le_of_bounds _ hM (hCoord i j)
    _ = _ := by dsimp only [M, L, D]; ring

end ForceNorms

section TerminalEnergy

open Proofs

variable {n : ℕ} {𝔤 E V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private noncomputable def terminalSlabPath {W : Type*} [TopologicalSpace W]
    {a b : ℝ} (hab : a ≤ b) {g : ℝ → Torus2 → W}
    (h : Continuous (fun p : Icc a b × Torus2 => g p.1 p.2)) : ℝ → C(Torus2, W) :=
  IccExtend hab (⟨fun s => ⟨g s, h.comp (continuous_const.prodMk continuous_id)⟩,
    ContinuousMap.continuous_of_continuous_uncurry _ h⟩ : C(Icc a b, C(Torus2, W)))

private theorem continuous_terminalSlabPath {W : Type*} [TopologicalSpace W]
    {a b : ℝ} (hab : a ≤ b) {g : ℝ → Torus2 → W}
    (h : Continuous (fun p : Icc a b × Torus2 => g p.1 p.2)) :
    Continuous (terminalSlabPath hab h) := by
  let f : C(Icc a b, C(Torus2, W)) := ⟨fun s => ⟨g s, h.comp
    (continuous_const.prodMk continuous_id)⟩,
    ContinuousMap.continuous_of_continuous_uncurry _ h⟩
  change Continuous (IccExtend hab f)
  exact f.continuous.Icc_extend'

private theorem terminalSlabPath_of_mem {W : Type*} [TopologicalSpace W]
    {a b : ℝ} (hab : a ≤ b) {g : ℝ → Torus2 → W}
    (h : Continuous (fun p : Icc a b × Torus2 => g p.1 p.2))
    {s : ℝ} (hs : s ∈ Icc a b) (y : Torus2) : terminalSlabPath hab h s y = g s y :=
  congrArg (fun f : C(Torus2, W) => f y) (IccExtend_of_mem hab _ hs)

private theorem contDiffOn_hessianCurvatureForce_zero (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {a b : ℝ} (hab : a < b)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → OneFormVal E}
    (hB : ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2)) (Icc a b ×ˢ univ))
    (hu : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2)) (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ 0 (fun p : ℝ × (Fin 2 → ℝ) =>
      covariantHessianCurvatureForce S act (B p.1) (u p.1) (torusProj p.2)) (Icc a b ×ˢ univ) := by
  let D := Icc a b ×ˢ (univ : Set (Fin 2 → ℝ))
  let U (i : Fin 2) (t : ℝ) (x : Torus2) := u t x i
  let P (j i : Fin 2) (t : ℝ) := covD act (B t) j (U i t)
  let F (i j : Fin 2) (t : ℝ) (x : Torus2) := curvature S (B t) x i j
  let DF (i j d : Fin 2) (t : ℝ) := covD S.bracket (B t) d (F i j t)
  let E₂ (i j d e : Fin 2) (t : ℝ) := covD S.bracket (B t) e (DF i j d t)
  have hU (i : Fin 2) : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => U i p.1 (torusProj p.2)) D :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i).contDiff.comp_contDiffOn hu
  have hP (j i : Fin 2) : ContDiffOn ℝ 0 (fun p : ℝ × (Fin 2 → ℝ) => P j i p.1 (torusProj p.2)) D :=
    contDiffOn_covD_torusLift act hab (m := 0) (u := U i) (hB.of_le (by simp))
      (by simpa using hU i) j
  have hF (i j : Fin 2) :
      ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => F i j p.1 (torusProj p.2)) D :=
    contDiffOn_curvature_torusLift S hab (m := 2) (by norm_num; exact hB) i j
  have hDF (i j d : Fin 2) :
      ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => DF i j d p.1 (torusProj p.2)) D :=
    contDiffOn_covD_torusLift S.bracket hab (m := 1) (u := F i j)
      (hB.of_le (by norm_num)) (by norm_num; exact hF i j) d
  have hE₂ (i j d e : Fin 2) :
      ContDiffOn ℝ 0 (fun p : ℝ × (Fin 2 → ℝ) => E₂ i j d e p.1 (torusProj p.2)) D :=
    contDiffOn_covD_torusLift S.bracket hab (m := 0) (u := DF i j d)
      (hB.of_le (by simp)) (by simpa using hDF i j d) e
  have hAct {f : Fin 2 → ℝ × (Fin 2 → ℝ) → 𝔤} {v : Fin 2 → ℝ × (Fin 2 → ℝ) → E}
      (hf : ∀ l, ContDiffOn ℝ 0 (f l) D) (hv : ∀ l, ContDiffOn ℝ 0 (v l) D) :
      ContDiffOn ℝ 0 (fun p => curvatureContraction act (fun l => f l p) (fun l => v l p)) D := by
    unfold curvatureContraction
    apply ContDiffOn.const_smul
    exact ContDiffOn.sum fun l _ => (act.toContinuousBilinearMap.contDiff.comp_contDiffOn
      (hf l)).clm_apply (hv l)
  apply contDiffOn_piLp'
  intro i
  apply contDiffOn_piLp'
  intro j
  apply contDiffOn_piLp'
  intro k
  change ContDiffOn ℝ 0 (fun p : ℝ × (Fin 2 → ℝ) =>
    curvatureContraction act (fun l => DF j l k p.1 (torusProj p.2)) (fun l =>
      P l i p.1 (torusProj p.2)) +
    curvatureContraction act (fun l => DF i l k p.1 (torusProj p.2)) (fun l =>
      P j l p.1 (torusProj p.2)) +
    curvatureContraction act (fun l => DF i l j p.1 (torusProj p.2)) (fun l =>
      P k l p.1 (torusProj p.2)) +
    curvatureContraction act (fun l => E₂ i l j k p.1 (torusProj p.2)) (fun l =>
      U l p.1 (torusProj p.2))) D
  exact (((hAct (fun l => (hDF j l k).of_le (by simp)) (fun l => hP l i)).add
    (hAct (fun l => (hDF i l k).of_le (by simp)) (fun l => hP j l))).add
    (hAct (fun l => (hDF i l j).of_le (by simp)) (fun l => hP k l))).add
    (hAct (fun l => hE₂ i l j k) (fun l => (hU l).of_le (by simp)))

/-- Quantitative terminal estimate for the actual Hessian of a smooth
zero-data forced solution on a positive slab. The three continuous norm
paths in the estimate are tied to the actual curvature and forcing. -/
theorem exists_terminalCovariantHessian_bound_forced_zero
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hAct : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u G : ℝ → Torus2 → OneFormVal E}
    (hu : ContDiffOn ℝ 4 (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2)) (Icc a b ×ˢ univ))
    (hu₀ : ∀ y, u a y = 0)
    (hG : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => G p.1 (torusProj p.2)) (Icc a b ×ˢ univ))
    (hEq : ∀ s ∈ Ioo a b, ∀ y, HasDerivAt (fun r => u r y)
      (covLapCurv S act (B s) (u s) y + G s y) s) :
    ∃ F : ℝ → C(Torus2, 𝔤), ∃ R : ℝ → C(Torus2, OneFormVal (OneFormVal (OneFormVal E))),
      ∃ H : Fin 2 → ℝ → C(Torus2, OneFormVal (OneFormVal (OneFormVal E))),
      (∀ s ∈ Icc a b, ∀ y, F s y = curvature S (B s) y 0 1 ∧
        R s y = covariantHessianCurvatureForce S act (B s) (u s) y ∧
        ∀ j, H j s y = covariantHessianForceFlux act (B s) (G s) j y) ∧
      ∀ x, let N (s : ℝ) := ∑ j : Fin 2, ‖H j s‖
        let L (s : ℝ) := ‖R s‖ + N s / Real.sqrt (2 * (b - s))
        ‖covariantHessianOneForm act (B b) (u b) x‖ ^ 2 ≤
          Real.exp (2 * ∫ s in a..b, 96 * ‖act.toContinuousBilinearMap‖ * ‖F s‖) *
            (4 * (∫ s in a..b, N s ^ 2) + 8 * (∫ s in a..b, L s) ^ 2) := by
  let Q (s : ℝ) := covariantHessianOneForm act (B s) (u s)
  let R₀ (s : ℝ) := covariantHessianCurvatureForce S act (B s) (u s)
  let F₀ (s : ℝ) (y : Torus2) := curvature S (B s) y 0 1
  let H₀ (j : Fin 2) (s : ℝ) := covariantHessianForceFlux act (B s) (G s) j
  let R₁ (s : ℝ) (y : Torus2) := covariantHessianHeatReaction S act (B s) y (Q s y)
  have hB₃ : ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ) :=
    (hB.1.of_le (by simp)).mono
      (Set.prod_mono (fun _ h => ⟨ha.trans_le h.1, h.2.trans hb⟩) Subset.rfl)
  have hB₁ := hB₃.of_le (show (1 : ℕ∞ω) ≤ 3 by norm_num)
  have hQ := contDiffOn_covariantHessianOneForm_torusLift_two act hab hB₃ hu
  have hF := contDiffOn_curvature_torusLift S hab (m := 2) (by norm_num; exact hB₃) 0 1
  have hR := contDiffOn_hessianCurvatureForce_zero S act hab hB₃ (hu.of_le (by norm_num))
  have hH (j : Fin 2) := contDiffOn_covariantHessianForceFlux_torusLift act hab hB₁ hG j
  let F := terminalSlabPath hab.le (continuous_torusLift_slab (f := F₀) hF.continuousOn)
  let R := terminalSlabPath hab.le (continuous_torusLift_slab (f := R₀) hR.continuousOn)
  let H (j : Fin 2) := terminalSlabPath hab.le
    (continuous_torusLift_slab (f := H₀ j) (hH j).continuousOn)
  have hH' (j : Fin 2) : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => H j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ) :=
    (hH j).congr (fun _ hp => terminalSlabPath_of_mem hab.le _ hp.1 _)
  have hQc : ∀ y, Q a y = 0 := by
    intro y
    change covariantHessianOneForm act (B a) (u a) y = 0
    rw [show u a = fun _ => 0 from funext hu₀]
    apply PiLp.ext
    intro i
    apply PiLp.ext
    intro j
    apply PiLp.ext
    intro k
    simp [covariantHessianOneForm_apply, covariantGradientOneForm, covariantGradient, covD,
      torusPartial]
  let c (s : ℝ) := 96 * ‖act.toContinuousBilinearMap‖ * ‖F s‖
  have hFc : Continuous F := continuous_terminalSlabPath hab.le _
  have hRc : Continuous R := continuous_terminalSlabPath hab.le _
  have hc : ContinuousOn c (Icc a b) := (continuous_const.mul hFc.norm).continuousOn
  have hReaction : Continuous (fun p : Icc a b × Torus2 => R₁ p.1 p.2) := by
    let D := Icc a b ×ˢ (univ : Set (Fin 2 → ℝ))
    have hFij (i j : Fin 2) : ContDiffOn ℝ 0 (fun p : ℝ × (Fin 2 → ℝ) =>
        curvature S (B p.1) (torusProj p.2) i j) D :=
      contDiffOn_curvature_torusLift S hab (m := 0) (by simpa using hB₁) i j
    have hQ₀ : ContDiffOn ℝ 0 (fun p : ℝ × (Fin 2 → ℝ) => Q p.1 (torusProj p.2)) D :=
      hQ.of_le (by simp)
    have hp (i j k : Fin 2) : ContDiffOn ℝ 0 (fun p : ℝ × (Fin 2 → ℝ) =>
        Q p.1 (torusProj p.2) i j k) D :=
      (contDiffOn_piLp 2).1 ((contDiffOn_piLp 2).1 ((contDiffOn_piLp 2).1 hQ₀ i) j) k
    have hContr {f : Fin 2 → ℝ × (Fin 2 → ℝ) → 𝔤} {g : Fin 2 → ℝ × (Fin 2 → ℝ) → E}
        (hf : ∀ l, ContDiffOn ℝ 0 (f l) D) (hg : ∀ l, ContDiffOn ℝ 0 (g l) D) :
        ContDiffOn ℝ 0 (fun p => curvatureContraction act (fun l => f l p) (fun l => g l p)) D := by
      unfold curvatureContraction
      apply ContDiffOn.const_smul
      exact ContDiffOn.sum fun l _ =>
        (act.toContinuousBilinearMap.contDiff.comp_contDiffOn (hf l)).clm_apply (hg l)
    apply continuous_torusLift_slab (f := R₁)
    apply (contDiffOn_zero (𝕜 := ℝ)).mp
    apply contDiffOn_piLp'
    intro i
    apply contDiffOn_piLp'
    intro j
    apply contDiffOn_piLp'
    intro k
    exact ((hContr (hFij k) (hp i j)).add (hContr (hFij j) (fun l => hp i l k))).add
      (hContr (hFij i) (fun l => hp l j k))
  refine ⟨F, R, H, fun s hs y => ⟨terminalSlabPath_of_mem hab.le _ hs y,
    terminalSlabPath_of_mem hab.le _ hs y, fun j => terminalSlabPath_of_mem hab.le _ hs y⟩, ?_⟩
  intro x
  apply lateCovariantHeat_terminal_norm_sq_le (covariantHessianHeatAction act)
      (covariantHessianHeatAction_skew act hSkew) hab x (R := R₁) hB₁ hQ hQc hReaction
      (c := c) hc (fun s _ => by dsimp only [c]; positivity)
      ?_ R hRc.continuousOn H hH' ?_
  · intro s hs y
    apply (inner_covariantHessianHeatReaction_le S act (B s) y (Q s y)).trans
    change 96 * ‖act.toContinuousBilinearMap‖ * ‖F₀ s y‖ * ‖Q s y‖ ^ 2 ≤
      (96 * ‖act.toContinuousBilinearMap‖ * ‖F s‖) * ‖Q s y‖ ^ 2
    rw [← terminalSlabPath_of_mem hab.le (continuous_torusLift_slab (f := F₀) hF.continuousOn)
      (Ioo_subset_Icc_self hs) y]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((F s).norm_coe_le_norm y) (by positivity)) (sq_nonneg _)
  · intro s hs y
    have hs' := Ioo_subset_Icc_self hs
    refine (hasDerivAt_covariantHessianOneForm_forced_divergence S act hAct ha hb hs hB hu
      (contDiff_torusLift_slice hG hs') (hEq s hs) y).congr_deriv ?_
    rw [show R s y = R₀ s y from terminalSlabPath_of_mem hab.le _ hs' y]
    have hFlux (j : Fin 2) : (H j s : Torus2 → _) = H₀ j s :=
      funext (terminalSlabPath_of_mem hab.le _ hs')
    simp only [hFlux, Q, R₀, H₀, R₁]

end TerminalEnergy

end YangMillsGlobal

end
