/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Frozen.Setting.TwoFormNorm
public import YangMillsGlobal.Heat.PositiveTimeEvolution
public import YangMillsGlobal.YMFlow.Defs
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.Curvature2d
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! # Time-weighted coefficient bounds for positive-time Yang–Mills flow -/

public section

open MeasureTheory Set
open scoped ContDiff

namespace YangMillsGlobal

private abbrev Direction := Fin 2 → ℝ

private theorem weighted_field_of_terminal_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p T C M : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (f d : ℝ → Torus2 → E)
    (hf : ∀ t ∈ Ioc 0 T, ∀ x, ContinuousOn (fun r => f r x) (Icc t T))
    (hd : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun r => f r x) (d t x) t)
    (hBound : ∀ t ∈ Ioo 0 T, ∀ x, t ^ (p + 1) * ‖d t x‖ ≤ C)
    (hend : ∀ x, ‖f T x‖ ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Ioc 0 T, ∀ x, t ^ p * ‖f t x‖ ≤ K := by
  refine ⟨C / p + T ^ p * M, add_nonneg (div_nonneg hC hp.le)
    (mul_nonneg (Real.rpow_nonneg hT.le _) hM), ?_⟩
  intro t ht x
  have hpower : ContinuousOn (fun r : ℝ => C * r ^ (-(p + 1))) (Icc t T) :=
    continuousOn_const.mul (continuousOn_id.rpow_const
      (fun _ hs => Or.inl (ht.1.trans_le hs.1).ne'))
  have hDiff := norm_sub_le_integral_of_norm_deriv_le_of_le ht.2 (hf t ht x)
    (fun r hr => (hd r ⟨ht.1.trans hr.1, hr.2⟩ x).differentiableAt.differentiableWithinAt)
    (Filter.Eventually.of_forall fun r hr => by
      have hr₀ : r ∈ Ioo 0 T := ⟨ht.1.trans hr.1, hr.2⟩
      rw [(hd r hr₀ x).deriv, Real.rpow_neg hr₀.1.le, ← div_eq_mul_inv]
      exact (le_div_iff₀ (Real.rpow_pos_of_pos hr₀.1 _)).mpr
        (by simpa only [mul_comm] using hBound r hr₀ x))
    (hpower.intervalIntegrable_of_Icc ht.2)
  have hzero : (0 : ℝ) ∉ uIcc t T := by
    rw [uIcc_of_le ht.2]
    exact fun hz => ht.1.not_ge hz.1
  rw [intervalIntegral.integral_const_mul,
    integral_rpow (Or.inr ⟨by linarith, hzero⟩), show -(p + 1) + 1 = -p by ring] at hDiff
  have hDis : ‖f t x - f T x‖ ≤ C / p * t ^ (-p) := by
    rw [norm_sub_rev]
    calc
      _ ≤ C * ((T ^ (-p) - t ^ (-p)) / (-p)) := hDiff
      _ = C / p * (t ^ (-p) - T ^ (-p)) := by rw [div_neg]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sub_le_self _ (Real.rpow_nonneg (ht.1.trans_le ht.2).le _)) (div_nonneg hC hp.le)
  have hTotal : ‖f t x‖ ≤ C / p * t ^ (-p) + M := by
    calc
      _ = ‖f t x - f T x + f T x‖ := by rw [sub_add_cancel]
      _ ≤ ‖f t x - f T x‖ + ‖f T x‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hDis (hend x)
  have hCancel : t ^ p * t ^ (-p) = 1 := by
    rw [← Real.rpow_add ht.1, add_neg_cancel, Real.rpow_zero]
  calc
    _ ≤ t ^ p * (C / p * t ^ (-p) + M) :=
      mul_le_mul_of_nonneg_left hTotal (Real.rpow_nonneg ht.1.le _)
    _ = C / p * (t ^ p * t ^ (-p)) + t ^ p * M := by ring
    _ ≤ _ := by
      rw [hCancel, mul_one]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow ht.1.le ht.2 hp.le) hM)

private theorem continuousOn_fixed_torusPoint {E : Type*} [TopologicalSpace E]
    {f : ℝ → Torus2 → E} {I : Set ℝ}
    (hf : ContinuousOn (fun q : ℝ × Direction => f q.1 (torusProj q.2)) (I ×ˢ univ))
    (x : Torus2) :
    ContinuousOn (fun r => f r x) I := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  exact hf.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun r hr => ⟨hr, mem_univ y⟩)

private theorem positiveSlab_subset {a T : ℝ} (ha : 0 < a) :
    Icc a T ×ˢ (univ : Set Direction) ⊆ Ioc 0 T ×ˢ univ :=
  Set.prod_mono (fun _ h => ⟨ha.trans_le h.1, h.2⟩) Subset.rfl

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Backward integration of the flow velocity gives the weighted connection
bound in the approximate Coulomb estimate. The horizon can be any positive
real number. -/
theorem exists_weighted_norm_ymFlow {S : YMHSetting n 𝔤 V} {κ T : ℝ}
    (hκ : 0 < κ) (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hDF : ∃ C : ℝ, ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      t ^ ((2 + κ) / 2) * ‖covDivCurvature S (B t) x‖ ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc 0 T, ∀ x : Torus2, t ^ (κ / 2) * ‖B t x‖ ≤ C := by
  obtain ⟨K, hK⟩ := hDF
  have hK₀ := (mul_nonneg (Real.rpow_nonneg hT.le _) (norm_nonneg _)).trans
    (hK T ⟨hT, le_rfl⟩ 0)
  have hC := continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice (f := B) hB.1 (show T ∈ Ioc 0 T from ⟨hT, le_rfl⟩)).continuous
  obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image hC.norm.continuousOn
  have hMbd (x : Torus2) : ‖B T x‖ ≤ M := hM (mem_image_of_mem _ (mem_univ x))
  refine weighted_field_of_terminal_bound (half_pos hκ) hT hK₀ ((norm_nonneg _).trans (hMbd 0))
    B (fun t x => -covDivCurvature S (B t) x) ?_ ?_ ?_ hMbd
  · intro t ht x
    exact (continuousOn_fixed_torusPoint hB.1.continuousOn x).mono
      (fun _ hr => ⟨ht.1.trans_le hr.1, hr.2⟩)
  · intro t ht x
    exact hB.2 t (by simpa only [interior_Ioc] using ht) x
  · intro t ht x
    simpa only [show κ / 2 + 1 = (2 + κ) / 2 by ring, norm_neg]
      using hK t (Ioo_subset_Ioc_self ht) x

omit [FiniteDimensional ℝ 𝔤] in
private theorem covD_torus_neg (act : 𝔤 →ₗ[ℝ] 𝔤 →ₗ[ℝ] 𝔤) (A : Torus2 → OneFormVal 𝔤)
    (j : Fin 2) (f : Torus2 → 𝔤) (x : Torus2) :
    covD act A j (fun y => -f y) x = -covD act A j f x := by
  simp [covD, torusPartial, deriv.fun_neg, add_comm]

private theorem contDiff_curvature_zero_one_of_connection (S : YMHSetting n 𝔤 V)
    {A : Torus2 → OneFormVal 𝔤} (hA : ContDiff ℝ 3 (A ∘ torusProj)) :
    ContDiff ℝ 2 ((fun x => curvature S A x 0 1) ∘ torusProj) := by
  have hComp (j : Fin 2) : ContDiff ℝ 3 ((fun x => A x j) ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp hA
  have hPartial (i j : Fin 2) : ContDiff ℝ 2 (torusPartial i (fun x => A x j) ∘ torusProj) := by
    rw [torusPartial_lift_eq ((hComp j).differentiable (by norm_num)) i]
    exact ((hComp j).fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hBr := (S.bracket.toContinuousBilinearMap.contDiff.comp
    ((hComp 0).of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num))).clm_apply
    ((hComp 1).of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num))
  exact ((hPartial 0 1).sub (hPartial 1 0)).add hBr

/-- In two dimensions the covariant divergence of the curvature divergence
vanishes. The curvature commutator here is the bracket of a curvature
component with itself. -/
theorem sum_covD_covDivCurvature_eq_zero_of_contDiff (S : YMHSetting n 𝔤 V)
    {A : Torus2 → OneFormVal 𝔤} (hA : ContDiff ℝ 3 (A ∘ torusProj)) (x : Torus2) :
    (∑ j, covD S.bracket A j (fun y => covDivCurvature S A y j) x) = 0 := by
  have hd (j : Fin 2) : Differentiable ℝ ((fun y => A y j) ∘ torusProj) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp hA).differentiable
      (by norm_num)
  let F (y : Torus2) := curvature S A y 0 1
  have hComm := covD_commutator_eq_bracket_curvature S A hd F
    (contDiff_curvature_zero_one_of_connection S hA) 0 1 x
  rw [show S.bracket (curvature S A x 0 1) (F x) = 0 from S.bracket_self _] at hComm
  rw [Fin.sum_univ_two, funext (covDivCurvature_apply_zero S A),
    funext (covDivCurvature_apply_one S A), covD_torus_neg, ← sub_eq_add_neg]
  exact hComm

/-- The ordinary divergence of a smooth positive-time Yang–Mills connection
has time derivative given by the bracket of the connection and the frozen
curvature divergence. -/
theorem IsYMFlowOn.hasDerivAt_divFlat {S : YMHSetting n 𝔤 V} {I : Set ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S I B)
    {t : ℝ} (ht : t ∈ interior I) (x : Torus2) :
    HasDerivAt (fun r => divFlat (B r) x)
      (∑ j, S.bracket (B t x j) (covDivCurvature S (B t) x j)) t := by
  let C := covDivCurvature S (B t)
  have hPart (j : Fin 2) :
      HasDerivAt (fun r => torusPartial j (fun y => B r y j) x)
        (torusPartial j (fun y => -(C y j)) x) t := by
    let P : OneFormVal 𝔤 →L[ℝ] 𝔤 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
    have hC (y : Torus2) : HasDerivAt (fun r => B r y j) (-(C y j)) t := by
      simpa only [P, Function.comp_def, map_neg, PiLp.proj_apply, C] using
        P.hasFDerivAt.comp_hasDerivAt t (hB.2 t ht y)
    have hComp : ContDiffOn ℝ 2 (fun q : ℝ × Direction => B q.1 (torusProj q.2) j)
        (I ×ˢ univ) := P.contDiff.comp_contDiffOn (hB.1.of_le (by simp))
    simpa only [covD, LinearMap.zero_apply, add_zero] using
      hasDerivAt_covD_time (A := B) (Ψ := fun r y => B r y j)
        (0 : 𝔤 →ₗ[ℝ] 𝔤 →ₗ[ℝ] 𝔤) ht hComp hC j x (hB.2 t ht x)
  have hA : ContDiff ℝ 3 (B t ∘ torusProj) :=
    contDiff_torusLift_slice (f := B) (hB.1.of_le (by simp)) (interior_subset ht)
  have hZero := sum_covD_covDivCurvature_eq_zero_of_contDiff S hA x
  simp only [covD, Finset.sum_add_distrib] at hZero
  have hVel : HasDerivAt (fun r => divFlat (B r) x)
      (∑ j, torusPartial j (fun y => -(C y j)) x) t := by
    simpa only [divFlat, Fin.sum_univ_two, Pi.add_def] using (hPart 0).add (hPart 1)
  have hNeg (j : Fin 2) :
      torusPartial j (fun y => -(C y j)) x = -torusPartial j (fun y => C y j) x := by
    simp only [torusPartial, deriv.fun_neg]
  rw [Finset.sum_congr rfl (fun j _ => hNeg j), Finset.sum_neg_distrib] at hVel
  have hEq : (∑ j, S.bracket (B t x j) (C x j)) =
      -(∑ j, torusPartial j (fun y => C y j) x) := by
    apply eq_neg_iff_add_eq_zero.mpr
    simpa only [add_comm, C] using hZero
  rw [hEq]
  exact hVel

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem continuousOn_divFlat_Icc {a T : ℝ} (haT : a < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ 1 (fun p : ℝ × Direction => B p.1 (torusProj p.2))
      (Icc a T ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × Direction => divFlat (B p.1) (torusProj p.2))
      (Icc a T ×ˢ univ) := by
  have hComp (j : Fin 2) : ContDiffOn ℝ (0 + 1)
      (fun p : ℝ × Direction => B p.1 (torusProj p.2) j) (Icc a T ×ˢ univ) := by
    simpa only [zero_add, Function.comp_def, PiLp.proj_apply] using
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp_contDiffOn hB
  have hp (j : Fin 2) := (contDiffOn_torusPartial_lift (m := 0)
    (f := fun r y => B r y j) haT (hComp j) j).continuousOn
  simpa only [divFlat, Fin.sum_univ_two, Pi.add_def] using (hp 0).add (hp 1)

/-- The ordinary divergence has the (t^{-κ}) estimate of the approximate
Coulomb argument. This integrates the exact divergence equation back from
the smooth terminal field. -/
theorem exists_weighted_norm_divFlat_ymFlow {S : YMHSetting n 𝔤 V} {κ T : ℝ}
    (hκ : 0 < κ) (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hDF : ∃ C : ℝ, ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      t ^ ((2 + κ) / 2) * ‖covDivCurvature S (B t) x‖ ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc 0 T, ∀ x : Torus2, t ^ κ * ‖divFlat (B t) x‖ ≤ C := by
  obtain ⟨P, hP₀, hP⟩ := exists_weighted_norm_ymFlow hκ hT hB hDF
  obtain ⟨Q, hQ⟩ := hDF
  have hQ₀ := (mul_nonneg (Real.rpow_nonneg hT.le _) (norm_nonneg _)).trans
    (hQ T ⟨hT, le_rfl⟩ 0)
  let br := S.bracket.toContinuousBilinearMap
  let C (t : ℝ) (x : Torus2) := ∑ j, S.bracket (B t x j) (covDivCurvature S (B t) x j)
  have hBound (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
      t ^ (κ + 1) * ‖C t x‖ ≤ (2 * ‖br‖) * (P * Q) := by
    let U := covDivCurvature S (B t) x
    have hTerm (j : Fin 2) :
        ‖S.bracket (B t x j) (U j)‖ ≤ ‖br‖ * ‖B t x‖ * ‖U‖ := by
      refine (br.le_opNorm₂ (B t x j) (U j)).trans ?_
      gcongr
      · exact PiLp.norm_apply_le (B t x) j
      · exact PiLp.norm_apply_le U j
    have hC : ‖C t x‖ ≤ 2 * ‖br‖ * ‖B t x‖ * ‖U‖ := by
      calc
        _ ≤ ∑ j : Fin 2, ‖S.bracket (B t x j) (U j)‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin 2, ‖br‖ * ‖B t x‖ * ‖U‖ :=
          Finset.sum_le_sum fun j _ => hTerm j
        _ = _ := by simp only [Fin.sum_univ_two]; ring
    calc
      _ ≤ t ^ (κ + 1) * (2 * ‖br‖ * ‖B t x‖ * ‖U‖) :=
        mul_le_mul_of_nonneg_left hC (Real.rpow_nonneg ht.1.le _)
      _ = (2 * ‖br‖) * ((t ^ (κ / 2) * ‖B t x‖) * (t ^ ((2 + κ) / 2) * ‖U‖)) := by
        rw [show κ + 1 = κ / 2 + (2 + κ) / 2 by ring, Real.rpow_add ht.1]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul (hP t ht x) (hQ t ht x)
          (mul_nonneg (Real.rpow_nonneg ht.1.le _) (norm_nonneg _)) hP₀)
        (by positivity)
  have hCon (a : ℝ) (ha : 0 < a) (haT : a < T) :
      ContinuousOn (fun p : ℝ × Direction => divFlat (B p.1) (torusProj p.2))
        (Icc a T ×ˢ univ) :=
    continuousOn_divFlat_Icc haT ((hB.1.mono (positiveSlab_subset ha)).of_le (by simp))
  have hHalf : T / 2 < T := by linarith only [hT]
  have hTermLift : Continuous (divFlat (B T) ∘ torusProj) :=
    (hCon (T / 2) (half_pos hT) hHalf).comp_continuous
      (continuous_const.prodMk continuous_id) (fun y => ⟨⟨hHalf.le, le_rfl⟩, mem_univ y⟩)
  have hTerm := continuous_of_continuous_comp_torusProj hTermLift
  obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image hTerm.norm.continuousOn
  have hMbd (x : Torus2) : ‖divFlat (B T) x‖ ≤ M :=
    hM (mem_image_of_mem _ (mem_univ x))
  refine weighted_field_of_terminal_bound (C := (2 * ‖br‖) * (P * Q))
    hκ hT (by positivity) ((norm_nonneg _).trans (hMbd 0))
    (fun t => divFlat (B t)) C ?_ ?_ ?_ hMbd
  · intro t ht x
    have ht₂ : t / 2 < T := (by linarith only [ht.1] : t / 2 < t).trans_le ht.2
    exact (continuousOn_fixed_torusPoint (hCon (t / 2) (half_pos ht.1) ht₂) x).mono
      (Icc_subset_Icc_left (by linarith only [ht.1]))
  · intro t ht x
    exact hB.hasDerivAt_divFlat (by simpa only [interior_Ioc] using ht) x
  · intro t ht x
    exact hBound t (Ioo_subset_Ioc_self ht) x

section ScalarCoefficients

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The scalar covariant potential after moving the ordinary first-order
term into divergence form. -/
@[expose] noncomputable def covLapDivergencePotential (act : 𝔤 →L[ℝ] E →L[ℝ] E)
    (A : Torus2 → OneFormVal 𝔤) (x : Torus2) : E →L[ℝ] E :=
  covLapZerothOrder act A x - ∑ j, torusPartial j (covLapFirstOrder act A j) x

omit [FiniteDimensional ℝ 𝔤] in
/-- In divergence form only the ordinary divergence of the connection
enters the differentiated zeroth-order coefficient. -/
theorem covLapDivergencePotential_eq (act : 𝔤 →L[ℝ] E →L[ℝ] E)
    {A : Torus2 → OneFormVal 𝔤} (hA : ContDiff ℝ 1 (A ∘ torusProj)) (x : Torus2) :
    covLapDivergencePotential act A x =
      (∑ j : Fin 2, (act (A x j)).comp (act (A x j))) - act (divFlat A x) := by
  have hPartial (j : Fin 2) :
      torusPartial j (covLapFirstOrder act A j) x =
        (2 : ℝ) • act (torusPartial j (fun y => A y j) x) := by
    obtain ⟨y, rfl⟩ := torusProj_surjective x
    let L := (2 : ℝ) • act
    have hA' : ContDiff ℝ 1 ((fun x => A x j) ∘ torusProj) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp hA
    have hd := hA'.differentiable (by norm_num) y
    have h := L.hasFDerivAt.comp y hd.hasFDerivAt
    change HasFDerivAt (covLapFirstOrder act A j ∘ torusProj) _ y at h
    rw [torusPartial_torusProj h.differentiableAt, torusPartial_torusProj hd, h.fderiv]
    rfl
  have hSum : (∑ j, torusPartial j (covLapFirstOrder act A j) x) =
      (2 : ℝ) • act (divFlat A x) := by
    simp only [hPartial, ← Finset.smul_sum, ← map_sum, divFlat]
  simp only [covLapDivergencePotential, covLapZerothOrder, hSum,
    Finset.sum_add_distrib, ← map_sum, divFlat, two_smul]
  abel

omit [FiniteDimensional ℝ 𝔤] in
private theorem norm_covLapDivergencePotential_le (act : 𝔤 →L[ℝ] E →L[ℝ] E)
    {A : Torus2 → OneFormVal 𝔤} (hA : ContDiff ℝ 1 (A ∘ torusProj)) (x : Torus2) :
    ‖covLapDivergencePotential act A x‖ ≤
      2 * (‖act‖ * ‖A x‖) ^ 2 + ‖act‖ * ‖divFlat A x‖ := by
  have hAct (j : Fin 2) : ‖act (A x j)‖ ≤ ‖act‖ * ‖A x‖ :=
    (act.le_opNorm _).trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (A x) j) (norm_nonneg _))
  have hSq (j : Fin 2) :
      ‖(act (A x j)).comp (act (A x j))‖ ≤ (‖act‖ * ‖A x‖) ^ 2 := by
    have hMul := mul_le_mul (hAct j) (hAct j) (norm_nonneg (act (A x j)))
      (mul_nonneg (norm_nonneg act) (norm_nonneg (A x)))
    exact ((act (A x j)).opNorm_comp_le _).trans (by simpa only [pow_two] using hMul)
  rw [covLapDivergencePotential_eq act hA]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (act.le_opNorm _))
  calc
    _ ≤ ∑ j : Fin 2, ‖(act (A x j)).comp (act (A x j))‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 2, (‖act‖ * ‖A x‖) ^ 2 := Finset.sum_le_sum fun j _ => hSq j
    _ = _ := by simp only [Fin.sum_univ_two]; ring

/-- The exact scalar divergence coefficients have the time weights
(t^{κ/2}) for the drift and (t^κ) for the corrected potential. -/
theorem exists_weighted_covLapDivergenceCoefficients {S : YMHSetting n 𝔤 V}
    (act : 𝔤 →L[ℝ] E →L[ℝ] E) {κ T : ℝ} (hκ : 0 < κ) (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hDF : ∃ C : ℝ, ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      t ^ ((2 + κ) / 2) * ‖covDivCurvature S (B t) x‖ ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      (∀ j, t ^ (κ / 2) * ‖covLapFirstOrder act (B t) j x‖ ≤ C) ∧
        t ^ κ * ‖covLapDivergencePotential act (B t) x‖ ≤ C := by
  obtain ⟨P, hP₀, hP⟩ := exists_weighted_norm_ymFlow hκ hT hB hDF
  obtain ⟨Q, hQ₀, hQ⟩ := exists_weighted_norm_divFlat_ymFlow hκ hT hB hDF
  let D := 2 * ‖act‖ * P
  let C := 2 * ‖act‖ ^ 2 * P ^ 2 + ‖act‖ * Q
  refine ⟨max D C, (show 0 ≤ D by dsimp only [D]; positivity).trans (le_max_left _ _), ?_⟩
  intro t ht x
  constructor
  · intro j
    have hj : ‖covLapFirstOrder act (B t) j x‖ ≤ 2 * ‖act‖ * ‖B t x‖ := by
      rw [covLapFirstOrder, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), mul_assoc]
      exact mul_le_mul_of_nonneg_left ((act.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (B t x) j) (norm_nonneg _))) zero_le_two
    refine le_trans ?_ (le_max_left D C)
    calc
      _ ≤ t ^ (κ / 2) * (2 * ‖act‖ * ‖B t x‖) :=
        mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg ht.1.le _)
      _ = (2 * ‖act‖) * (t ^ (κ / 2) * ‖B t x‖) := by ring
      _ ≤ D := mul_le_mul_of_nonneg_left (hP t ht x) (by positivity)
  · have hSmooth := contDiff_torusLift_slice (f := B) (hB.1.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)) ht
    have hPower : t ^ κ = (t ^ (κ / 2)) ^ 2 := by
      rw [pow_two, ← Real.rpow_add ht.1]
      congr 1
      ring
    refine le_trans ?_ (le_max_right D C)
    calc
      _ ≤ t ^ κ * (2 * (‖act‖ * ‖B t x‖) ^ 2 + ‖act‖ * ‖divFlat (B t) x‖) :=
        mul_le_mul_of_nonneg_left (norm_covLapDivergencePotential_le act hSmooth x)
          (Real.rpow_nonneg ht.1.le _)
      _ = 2 * ‖act‖ ^ 2 * (t ^ (κ / 2) * ‖B t x‖) ^ 2 +
          ‖act‖ * (t ^ κ * ‖divFlat (B t) x‖) := by rw [hPower]; ring
      _ ≤ C := add_le_add
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg ht.1.le _) (norm_nonneg _)) (hP t ht x) 2)
          (by positivity))
        (mul_le_mul_of_nonneg_left (hQ t ht x) (norm_nonneg act))

end ScalarCoefficients

section CurvatureCoefficients

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The curvature-coupled potential after moving the drift into divergence
form. Its carrier is the paper's squared-sum one-form norm. -/
@[expose] noncomputable def covLapCurvDivergencePotential (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →L[ℝ] W →L[ℝ] W) (A : Torus2 → OneFormVal 𝔤) (x : Torus2) :
    OneFormVal W →L[ℝ] OneFormVal W :=
  covLapCurvZerothOrder S act A x - ∑ j, torusPartial j (covLapCurvFirstOrder act A j) x

private theorem torusPartial_map_linear {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : Torus2 → E} (hf : ContDiff ℝ 1 (f ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    torusPartial j (L ∘ f) x = L (torusPartial j f x) := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hD := hf.differentiable (by simp) y
  have h := L.hasFDerivAt.comp y hD.hasFDerivAt
  change HasFDerivAt ((L ∘ f) ∘ torusProj) _ y at h
  rw [torusPartial_torusProj h.differentiableAt, torusPartial_torusProj hD, h.fderiv]
  rfl

omit [FiniteDimensional ℝ 𝔤] in
private theorem torusPartial_covLapCurvFirstOrder_apply (act : 𝔤 →L[ℝ] W →L[ℝ] W)
    {A : Torus2 → OneFormVal 𝔤} (hA : ContDiff ℝ 1 (A ∘ torusProj))
    (i j : Fin 2) (x : Torus2) (v : OneFormVal W) :
    torusPartial j (covLapCurvFirstOrder act A j) x v i =
      torusPartial j (covLapFirstOrder act A j) x (v i) := by
  let P : OneFormVal W →L[ℝ] W := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => W) i
  let E₁ : (OneFormVal W →L[ℝ] OneFormVal W) →L[ℝ] W :=
    P.comp (ContinuousLinearMap.apply ℝ (OneFormVal W) v)
  let E₂ : (W →L[ℝ] W) →L[ℝ] W := ContinuousLinearMap.apply ℝ W (v i)
  have hA₀ : ContDiffOn ℝ 1 (fun p : ℝ × Direction => A (torusProj p.2))
      (Icc (0 : ℝ) 1 ×ˢ univ) :=
    (hA.comp contDiff_snd).contDiffOn
  have h₁ := contDiff_torusLift_slice
    (f := fun _ => covLapCurvFirstOrder act A j)
    (contDiffOn_covLapCurvFirstOrder_lift (B := fun _ => A) act hA₀ j)
    (left_mem_Icc.mpr zero_le_one)
  have h₂ := contDiff_torusLift_slice
    (f := fun _ => covLapFirstOrder act A j)
    (contDiffOn_covLapFirstOrder_lift (B := fun _ => A) act hA₀ j)
    (left_mem_Icc.mpr zero_le_one)
  have hEq : E₁ ∘ covLapCurvFirstOrder act A j = E₂ ∘ covLapFirstOrder act A j :=
    funext fun y => covLapCurvFirstOrder_apply act A j y v i
  change E₁ (torusPartial j (covLapCurvFirstOrder act A j) x) =
    E₂ (torusPartial j (covLapFirstOrder act A j) x)
  rw [← torusPartial_map_linear E₁ h₁, hEq, torusPartial_map_linear E₂ h₂]

/-- The corrected one-form potential is the scalar corrected potential on
each component together with twice the curvature action. -/
theorem covLapCurvDivergencePotential_apply (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →L[ℝ] W →L[ℝ] W) {A : Torus2 → OneFormVal 𝔤}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (x : Torus2) (v : OneFormVal W) (i : Fin 2) :
    covLapCurvDivergencePotential S act A x v i =
      covLapDivergencePotential act A x (v i) +
        ∑ j, (2 : ℝ) • act (curvature S A x i j) (v j) := by
  let P : OneFormVal W →L[ℝ] W := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => W) i
  change P (covLapCurvDivergencePotential S act A x v) = _
  simp only [covLapCurvDivergencePotential, covLapDivergencePotential, sub_apply, sum_apply,
    map_sub, map_sum, P, PiLp.proj_apply, torusPartial_covLapCurvFirstOrder_apply act hA,
    covLapCurvZerothOrder_apply]
  abel

private theorem norm_oneForm_le_two_mul_of_component_bound {u : OneFormVal W} {D : ℝ}
    (hD : 0 ≤ D) (h : ∀ i, ‖u i‖ ≤ D) : ‖u‖ ≤ 2 * D := by
  have hSq (i : Fin 2) := pow_le_pow_left₀ (norm_nonneg _) (h i) 2
  have hEq := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 => W) u
  rw [Fin.sum_univ_two] at hEq
  by_contra! hn
  have hLt := pow_lt_pow_left₀ hn (mul_nonneg zero_le_two hD) (by norm_num : 2 ≠ 0)
  nlinarith only [hSq 0, hSq 1, hEq, hLt, sq_nonneg D]

private theorem norm_curvature_component_le_twoFormNorm (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (x : Torus2) (i j : Fin 2) :
    ‖curvature S A x i j‖ ≤ twoFormNorm (curvature S A x) := by
  rw [twoFormNorm_curvature_eq_norm]
  fin_cases i <;> fin_cases j
  · rw [curvature_self, norm_zero]
    exact norm_nonneg _
  · exact le_rfl
  · change ‖curvature S A x 1 0‖ ≤ ‖curvature S A x 0 1‖
    rw [curvature_swap S A x 0 1, norm_neg]
  · rw [curvature_self, norm_zero]
    exact norm_nonneg _

/-- The drift and corrected potential of the curvature-coupled equation
satisfy the time weights used for propagation of the rough datum. -/
theorem exists_weighted_covLapCurvDivergenceCoefficients {S : YMHSetting n 𝔤 V}
    (act : 𝔤 →L[ℝ] W →L[ℝ] W) {κ T : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hF : ∃ C : ℝ, ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      t ^ ((1 + κ) / 2) * twoFormNorm (curvature S (B t) x) ≤ C)
    (hDF : ∃ C : ℝ, ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      t ^ ((2 + κ) / 2) * ‖covDivCurvature S (B t) x‖ ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      (∀ j, t ^ (κ / 2) * ‖covLapCurvFirstOrder act (B t) j x‖ ≤ C) ∧
        t ^ ((1 + κ) / 2) * ‖covLapCurvDivergencePotential S act (B t) x‖ ≤ C := by
  obtain ⟨M, hM₀, hM⟩ := exists_weighted_covLapDivergenceCoefficients act hκ hT hB hDF
  obtain ⟨K, hK⟩ := hF
  have hK₀ : 0 ≤ K :=
    (mul_nonneg (Real.rpow_nonneg hT.le _) (Real.sqrt_nonneg _)).trans (hK T ⟨hT, le_rfl⟩ 0)
  let q := (1 + κ) / 2
  let L := T ^ (q - κ) * M
  let D := 2 * (L + 4 * ‖act‖ * K)
  have hq : 0 ≤ q - κ := by dsimp only [q]; linarith only [hκ']
  have hL : 0 ≤ L := mul_nonneg (Real.rpow_nonneg hT.le _) hM₀
  refine ⟨max (2 * M) D, (mul_nonneg zero_le_two hM₀).trans (le_max_left _ _), ?_⟩
  intro t ht x
  have hSmooth := contDiff_torusLift_slice (f := B) (hB.1.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)) ht
  have hBounds := hM t ht x
  constructor
  · intro j
    have hOp : ‖covLapCurvFirstOrder act (B t) j x‖ ≤ 2 * ‖covLapFirstOrder act (B t) j x‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      rw [mul_assoc]
      apply norm_oneForm_le_two_mul_of_component_bound (by positivity)
      intro i
      rw [covLapCurvFirstOrder_apply]
      exact ((covLapFirstOrder act (B t) j x).le_opNorm (v i)).trans
        (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v i) (norm_nonneg _))
    apply le_trans _ (le_max_left _ _)
    calc
      _ ≤ t ^ (κ / 2) * (2 * ‖covLapFirstOrder act (B t) j x‖) :=
        mul_le_mul_of_nonneg_left hOp (Real.rpow_nonneg ht.1.le _)
      _ ≤ 2 * M := by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (hBounds.1 j) zero_le_two
  · let A := B t
    let m := ‖covLapDivergencePotential act A x‖
    let k := twoFormNorm (curvature S A x)
    have hk : 0 ≤ k := Real.sqrt_nonneg _
    have hOp : ‖covLapCurvDivergencePotential S act A x‖ ≤ 2 * (m + 4 * ‖act‖ * k) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      rw [mul_assoc]
      apply norm_oneForm_le_two_mul_of_component_bound (by positivity)
      intro i
      have hFv (j : Fin 2) :
          ‖(2 : ℝ) • act (curvature S A x i j) (v j)‖ ≤ 2 * ‖act‖ * k * ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
        have hC : ‖act (curvature S A x i j)‖ ≤ ‖act‖ * k :=
          (act.le_opNorm (curvature S A x i j)).trans
            (mul_le_mul_of_nonneg_left (norm_curvature_component_le_twoFormNorm S A x i j)
              (norm_nonneg act))
        calc
          _ ≤ 2 * (‖act (curvature S A x i j)‖ * ‖v j‖) :=
            mul_le_mul_of_nonneg_left ((act (curvature S A x i j)).le_opNorm _) zero_le_two
          _ ≤ 2 * ((‖act‖ * k) * ‖v‖) := mul_le_mul_of_nonneg_left
            (mul_le_mul hC (PiLp.norm_apply_le v j) (norm_nonneg (v j))
              (mul_nonneg (norm_nonneg act) hk))
            zero_le_two
          _ = _ := by ring
      rw [covLapCurvDivergencePotential_apply S act hSmooth]
      calc
        _ ≤ ‖covLapDivergencePotential act A x (v i)‖ +
            ∑ j, ‖(2 : ℝ) • act (curvature S A x i j) (v j)‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
        _ ≤ m * ‖v‖ + ∑ _j : Fin 2, 2 * ‖act‖ * k * ‖v‖ :=
          add_le_add (((covLapDivergencePotential act A x).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v i)
              (norm_nonneg (covLapDivergencePotential act A x))))
            (Finset.sum_le_sum fun j _ => hFv j)
        _ = _ := by simp only [Fin.sum_univ_two]; ring
    have hqκ : t ^ q * m ≤ L := by
      rw [show t ^ q = t ^ (q - κ) * t ^ κ by rw [← Real.rpow_add ht.1, sub_add_cancel],
        mul_assoc]
      exact mul_le_mul (Real.rpow_le_rpow ht.1.le ht.2 hq) hBounds.2
        (mul_nonneg (Real.rpow_nonneg ht.1.le _) (norm_nonneg _))
        (Real.rpow_nonneg hT.le _)
    apply le_trans _ (le_max_right _ _)
    calc
      _ ≤ t ^ q * (2 * (m + 4 * ‖act‖ * k)) :=
        mul_le_mul_of_nonneg_left hOp (Real.rpow_nonneg ht.1.le _)
      _ = 2 * (t ^ q * m + 4 * ‖act‖ * (t ^ q * k)) := by ring
      _ ≤ D := mul_le_mul_of_nonneg_left (add_le_add hqκ
        (mul_le_mul_of_nonneg_left (hK t ht x) (by positivity))) zero_le_two

end CurvatureCoefficients

end YangMillsGlobal

end
