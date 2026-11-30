/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.RayTransport
public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
import YangMillsGlobal.Heat.TransportInverse
import YangMillsGlobal.Heat.LocalizedRayTransport
import YangMillsGlobal.Heat.ActualRayCurvatureNorm
import YangMillsGlobal.Heat.TimeReflectionCurvatureNorm
import YangMillsGlobal.SmoothData.EnergyIdentity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Triangle defect of parallel transport

The positive-base ray estimate in TeX L5084–5118 controls the change from the direct
transport to the two-edge transport. The estimate is used for the high × high
resonance in issue #106 (TeX L11753–11778).
-/

public section

namespace YangMillsGlobal.Proofs

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology

variable {n : ℕ} {𝔤 E V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem triangle_norm_curvature_component_le
    (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤) (x : Torus2) (i j : Fin 2) :
    ‖curvature S A x i j‖ ≤ ‖curvature S A x 0 1‖ := by
  fin_cases i <;> fin_cases j
  · rw [curvature_self, norm_zero]
    exact norm_nonneg _
  · exact le_rfl
  · change ‖curvature S A x 1 0‖ ≤ ‖curvature S A x 0 1‖
    rw [curvature_swap S A x 0 1, norm_neg]
  · rw [curvature_self, norm_zero]
    exact norm_nonneg _

private theorem triangle_continuous_sup
    {I : Set ℝ} {f : ℝ → Torus2 → ℝ} (hf : Continuous (fun p : I × Torus2 => f p.1 p.2)) :
    let m (u : ℝ) := ⨆ x : Torus2, f u x
    ContinuousOn m I ∧
      (∀ u ∈ I, ∀ x, f u x ≤ m u) ∧
      (∀ u ∈ I, ENNReal.ofReal (m u) = ⨆ x : Torus2, ENNReal.ofReal (f u x)) := by
  intro m
  have hc (u : I) : Continuous (f u) := hf.comp (continuous_const.prodMk continuous_id)
  have hb (u : I) : BddAbove (range (f u)) := isCompact_range (hc u) |>.bddAbove
  refine ⟨?_, fun u hu x => le_ciSup (hb ⟨u, hu⟩) x, fun u hu => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun u : I => sSup (range (f u)))
    simpa only [image_univ] using
      (isCompact_univ : IsCompact (univ : Set Torus2)).continuous_sSup
        (f := fun (u : I) x => f u x) hf
  · obtain ⟨x, hx, heq, _⟩ :=
      (isCompact_univ : IsCompact (univ : Set Torus2)).exists_sSup_image_eq_and_ge
        univ_nonempty (hc ⟨u, hu⟩).continuousOn
    rw [image_univ] at heq
    apply le_antisymm
    · rw [show m u = f u x from heq]
      exact le_iSup (fun x => ENNReal.ofReal (f u x)) x
    · exact iSup_le fun x => ENNReal.ofReal_le_ofReal (le_ciSup (hb ⟨u, hu⟩) x)

private theorem triangle_integral_ofReal {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hf₀ : ∀ u ∈ Icc a b, 0 ≤ f u) :
    ENNReal.ofReal (∫ u in a..b, f u) = ∫⁻ u in Icc a b, ENNReal.ofReal (f u) := by
  rw [intervalIntegral.integral_of_le hab, restrict_Ioc_eq_restrict_Icc]
  exact ofReal_integral_eq_lintegral_ofReal (hf.integrableOn_compact isCompact_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc hf₀)

private theorem triangle_sqrt_lag_sub_le {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) :
    Real.sqrt (a + d) - Real.sqrt a ≤ Real.sqrt d := by
  have h : Real.sqrt (a + d) ≤ Real.sqrt a + Real.sqrt d := (Real.sqrt_le_iff).2
    ⟨add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg d), by
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hd,
        mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg d)]⟩
  linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem triangle_norm_sub_le_of_derivative_bound
    [NormedSpace ℝ E]
    {a d ρ w M : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hρ : 0 ≤ ρ) (hw : 0 ≤ w) (hM : 0 ≤ M)
    {G G' : ℝ → E} (hG : ContinuousOn G (Icc 0 1))
    (hG' : ∀ u ∈ Ico (0 : ℝ) 1, HasDerivWithinAt G (G' u) (Ici u) u)
    (hbound : ∀ u ∈ Ico (0 : ℝ) 1,
      ‖G' u‖ ≤ M * (ρ * d / (a + u * d) + w * (1 + 2 * ρ / Real.sqrt (a + u * d)))) :
    ‖G 1 - G 0‖ ≤ 4 * M *
      (ρ * Real.log ((a + d) / a) + w * (1 + ρ / Real.sqrt d)) := by
  -- The logarithm and square root give a primitive of the derivative majorant.
  let L (u : ℝ) := a + u * d
  let H (u : ℝ) := M * (ρ * (Real.log (L u) - Real.log a) +
    w * (u + (4 * ρ / d) * (Real.sqrt (L u) - Real.sqrt a)))
  have hL (u : ℝ) (hu : 0 ≤ u) : 0 < L u :=
    ha.trans_le (le_add_of_nonneg_right (mul_nonneg hu hd.le))
  have hH₀ : H 0 = 0 := by simp [H, L]
  have hHc : ContinuousOn H (Icc 0 1) := by
    have hLc : Continuous L := continuous_const.add (continuous_id.mul continuous_const)
    have hlog := hLc.continuousOn.log (fun u (hu : u ∈ Icc (0 : ℝ) 1) => (hL u hu.1).ne')
    exact ((hlog.sub continuousOn_const).const_mul ρ |>.add
      (continuousOn_id.add ((hLc.sqrt.continuousOn.sub continuousOn_const).const_mul _)
        |>.const_mul w)).const_mul M
  have hHd (u : ℝ) (hu : u ∈ Ico (0 : ℝ) 1) :
      HasDerivAt H (M * (ρ * d / L u + w * (1 + 2 * ρ / Real.sqrt (L u)))) u := by
    have hLd : HasDerivAt L d u := by
      simpa only [L, id_eq, one_mul] using ((hasDerivAt_id u).mul_const d).const_add a
    have hlog := ((hLd.log (hL u hu.1).ne').sub_const (Real.log a)).const_mul ρ
    have hsq := ((hLd.sqrt (hL u hu.1).ne').sub_const (Real.sqrt a)).const_mul (4 * ρ / d)
    refine ((hlog.add (((hasDerivAt_id u).add hsq).const_mul w)).const_mul M).congr_deriv ?_
    field_simp [(hL u hu.1).ne', hd.ne', (Real.sqrt_pos.2 (hL u hu.1)).ne']
    ring
  have hle : ‖G 1 - G 0‖ ≤ H 1 :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary' (hG.sub continuousOn_const)
      (fun u hu => (hG' u hu).sub_const (G 0)) (by simp [hH₀])
      hHc (fun u hu => (hHd u hu).hasDerivWithinAt) hbound ⟨zero_le_one, le_rfl⟩
  refine hle.trans ?_
  have hlog : 0 ≤ Real.log ((a + d) / a) := Real.log_nonneg ((le_div_iff₀ ha).2 (by linarith))
  have hsqrt : 0 < Real.sqrt d := Real.sqrt_pos.2 hd
  have hsq : (4 * ρ / d) * (Real.sqrt (a + d) - Real.sqrt a) ≤ 4 * (ρ / Real.sqrt d) := by
    refine (mul_le_mul_of_nonneg_left (triangle_sqrt_lag_sub_le ha.le hd.le)
      (by positivity)).trans_eq ?_
    field_simp [hd.ne', hsqrt.ne']
    rw [Real.sq_sqrt hd.le]
  have hq : 0 ≤ ρ / Real.sqrt d := by positivity
  simp only [H, L, one_mul, ← Real.log_div (by positivity : a + d ≠ 0) ha.ne']
  calc
    _ ≤ M * (ρ * Real.log ((a + d) / a) + w * (1 + 4 * (ρ / Real.sqrt d))) :=
      mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right hsq 1) hw) _) hM
    _ ≤ _ := by
      have h := mul_nonneg hρ hlog
      rw [mul_comm 4 M, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hM
      linarith [mul_nonneg hw (by norm_num : (0 : ℝ) ≤ 3)]

private theorem triangle_norm_spatial_variation_le
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {r T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc r T ×ˢ univ))
    (z δ : Fin 2 → ℝ) {l : ℝ} (hl : l ∈ Ioo 0 (T - r))
    (hδ : ∀ i, |δ i| < Real.pi) (j : Fin 2) {a f : ℝ → ℝ}
    (ha₀ : ∀ u ∈ Icc r (r + l), 0 ≤ a u) (hf₀ : ∀ u ∈ Icc r (r + l), 0 ≤ f u)
    (ha : IntervalIntegrable a volume r (r + l)) (hf : IntervalIntegrable f volume r (r + l))
    (hf₂ : IntervalIntegrable (fun u => f u ^ 2) volume r (r + l))
    (hTime : ∀ u ∈ Ioc r (r + l), ∀ x j, ‖deriv (fun v => B v x) u j‖ ≤ a u)
    (hCurv : ∀ u ∈ Ioo r (r + l), ∀ x i j, ‖curvature S (B u) x i j‖ ≤ f u) :
    let U (p : ℝ × (Fin 2 → ℝ)) := transportAlongRay act hskew hB.continuousOn z p.1 p.2 1
    ‖fderiv ℝ U (l, δ) (0, Pi.single j 1) +
        (act.toContinuousBilinearMap (B (r + l) (torusProj (z + δ)) j)).comp (U (l, δ))‖ ≤
      ‖act.toContinuousBilinearMap‖ *
        ((∫ u in r..(r + l), a u) + ((∑ i : Fin 2, |δ i|) / Real.sqrt (3 * l)) *
          Real.sqrt (∫ u in r..(r + l), f u ^ 2)) := by
  intro U
  have hU : DifferentiableAt ℝ U (l, δ) :=
    ((contDiffOn_transportAlongRay act hskew hB z).contDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hl, mem_univ _⟩)).differentiableAt (by simp)
  have hInt : 0 ≤ ∫ u in r..(r + l), a u :=
    intervalIntegral.integral_nonneg (by linarith [hl.1]) ha₀
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro e
  let W := localizedRayTransportField act hskew hB.continuousOn (fun _ => 1) z l e
  have hW := localizedRayTransportField_eventuallyEq act hskew hB.continuousOn z l e hδ
    (ψ := fun _ => 1) (Eventually.of_forall fun _ => rfl)
  let L : (Fin 2 → ℝ) →L[ℝ] ℝ × (Fin 2 → ℝ) :=
    (0 : (Fin 2 → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)
  have hTr : HasFDerivAt (fun x : Fin 2 → ℝ => (l, x - z)) L (z + δ) :=
    (hasFDerivAt_const l (z + δ)).prodMk ((hasFDerivAt_id _).sub_const z)
  let ev : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E e
  have hUd : HasFDerivAt (fun p => U p e) (ev.comp (fderiv ℝ U (l, δ))) (l, δ) :=
    ev.hasFDerivAt.comp (l, δ) hU.hasFDerivAt
  have hUd' : HasFDerivAt (fun p => U p e) (ev.comp (fderiv ℝ U (l, δ)))
      (l, (z + δ) - z) := by
    rw [add_sub_cancel_left]
    exact hUd
  have hW' : W ∘ torusProj =ᶠ[𝓝 (z + δ)] (fun p => U p e) ∘ (fun x => (l, x - z)) := hW
  have hWd : HasFDerivAt (W ∘ torusProj) ((ev.comp (fderiv ℝ U (l, δ))).comp L) (z + δ) :=
    (hUd'.comp (z + δ) hTr).congr_of_eventuallyEq hW'
  have hPart : torusPartial j W (torusProj (z + δ)) = fderiv ℝ U (l, δ) (0, Pi.single j 1) e := by
    rw [torusPartial_torusProj hWd.differentiableAt, hWd.fderiv]
    simp [L, ev]
  have hW₀ : W (torusProj (z + δ)) = U (l, δ) e := by
    simpa only [add_sub_cancel_left] using hW.eq_of_nhds
  have hb := norm_covD_localizedRayTransportField_le_time_curvature_majorants_lagWalls
    S act hskew hBracket hB z (Ioo_subset_Ioc_self hl) j e hδ (ψ := fun _ => 1)
    (Eventually.of_forall fun _ => rfl) ha₀ hf₀ ha hf hf₂
    (fun u hu x => hTime u (Ioo_subset_Ioc_self hu) x j) (fun u hu x i => hCurv u hu x i j)
  change ‖covD act (B (r + l)) j W (torusProj (z + δ))‖ ≤ _ at hb
  rw [covD, hPart, hW₀] at hb
  exact hb

private theorem triangle_transport_defect_le_of_majorants
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {r s t T : ℝ} (hrs : r < s) (hst : s < t) (htT : t ≤ T)
    (hrB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc r T ×ˢ univ))
    (hsB : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc s T ×ˢ univ)) (z y x : Fin 2 → ℝ)
    (hx : ‖x - z‖ ≤ (1 / 10 : ℝ)) (hy : ‖y - z‖ ≤ (1 / 10 : ℝ))
    {a f : ℝ → ℝ} (ha : ContinuousOn a (Icc r t)) (hf : ContinuousOn f (Icc r t))
    (ha₀ : ∀ u ∈ Icc r t, 0 ≤ a u) (hf₀ : ∀ u ∈ Icc r t, 0 ≤ f u)
    (hTime : ∀ u ∈ Ioo r t, ∀ x j, ‖deriv (fun v => B v x) u j‖ ≤ a u)
    (hCurv : ∀ u ∈ Ioo r t, ∀ x i j, ‖curvature S (B u) x i j‖ ≤ f u) :
    let ρ := max ‖x - z‖ ‖y - z‖
    let direct := transportAlongRay act hskew hrB.continuousOn z (t - r) (x - z) 1
    let first := transportAlongRay act hskew hrB.continuousOn z (s - r) (y - z) 1
    let last := transportAlongRay act hskew hsB y (t - s) (x - y) 1
    ‖direct - last.comp first‖ ≤
      8 * ‖act.toContinuousBilinearMap‖ *
        (ρ * Real.log ((t - r) / (s - r)) + ‖x - y‖ * (1 + ρ / Real.sqrt (t - s))) *
        ((∫ u in r..t, a u) + Real.sqrt (∫ u in r..t, f u ^ 2)) := by
  intro ρ direct first last
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let A := act.toContinuousBilinearMap
  have hA₀ : 0 ≤ ‖A‖ := norm_nonneg A
  let d := t - s
  let v := x - y
  let q (u : ℝ) : ℝ × (Fin 2 → ℝ) := (s - r + u * d, (y - z) + u • v)
  let U (p : ℝ × (Fin 2 → ℝ)) := transportAlongRay act hskew hrB.continuousOn z p.1 p.2 1
  let P := transportAlongRay act hskew hsB y d v
  -- Compare direct transport in the frame carried along the last edge.
  let G (u : ℝ) := (P u).adjoint.comp (U (q u))
  let J := ∫ u in r..t, a u
  let K := Real.sqrt (∫ u in r..t, f u ^ 2)
  have hd : 0 < d := sub_pos.mpr hst
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans (le_max_left _ _)
  have hrt : r < t := hrs.trans hst
  have hrT : r < T := hrt.trans_le htT
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hPspec := transportAlongRay_spec act hskew hsB y v
    (lag := d) ⟨hd.le, sub_le_sub_right htT _⟩
  have hPnorm (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : ‖P u‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun e => by
      rw [one_mul]
      exact (norm_transportAlongRay_apply act hskew hsB y v
        ⟨hd.le, sub_le_sub_right htT _⟩ hu e).le
  have hq (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : (q u).1 ∈ Icc 0 (T - r) := by
    have h := mul_le_of_le_one_left hd.le hu.2
    exact ⟨by dsimp [q]; linarith [mul_nonneg hu.1 hd.le], by dsimp [q, d] at *; linarith⟩
  have hqi (u : ℝ) (hu : u ∈ Ico (0 : ℝ) 1) :
      (q u).1 ∈ Ioo 0 (T - r) ∧ r + (q u).1 < t := by
    have h := mul_lt_of_lt_one_left hd hu.2
    have hp := mul_nonneg hu.1 hd.le
    dsimp [q, d] at *
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  have hδ (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : ‖(q u).2‖ ≤ ρ := by
    have he : (q u).2 = (1 - u) • (y - z) + u • (x - z) := by
      ext i
      simp only [q, v, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hu.2),
      Real.norm_of_nonneg hu.1]
    calc
      _ ≤ (1 - u) * ρ + u * ρ :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr hu.2))
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hu.1)
      _ = _ := by ring
  have hsum (w : Fin 2 → ℝ) : (∑ j : Fin 2, |w j|) ≤ 2 * ‖w‖ := by
    have hb (j : Fin 2) : |w j| ≤ ‖w‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm w j
    rw [Fin.sum_univ_two, two_mul]
    exact add_le_add (hb 0) (hb 1)
  have hqc : Continuous q :=
    (continuous_const.add (continuous_id.mul continuous_const)).prodMk
      (continuous_const.add (continuous_id.smul continuous_const))
  have hGc : ContinuousOn G (Icc 0 1) := by
    have hPc : ContinuousOn P (Icc 0 1) :=
      fun u hu => (hPspec.2.1 u hu).continuousWithinAt
    have hUc : ContinuousOn U (Icc 0 (T - r) ×ˢ univ) :=
      fun p hp => (differentiableWithinAt_transportAlongRay_lagWalls act hskew hrB z
        hrT hp.1 h1).continuousWithinAt
    exact (ContinuousLinearMap.adjoint.continuous.comp_continuousOn hPc).clm_comp
      (hUc.comp hqc.continuousOn fun u hu => ⟨hq u hu, mem_univ _⟩)
  let D (u : ℝ) := fderiv ℝ U (q u)
  let C (u : ℝ) := A (connectionAlongRay B s y d v u)
  let W (u : ℝ) := (P u).adjoint.comp (D u (d, v) + (C u).comp (U (q u)))
  have hGd (u : ℝ) (hu : u ∈ Ico (0 : ℝ) 1) : HasDerivWithinAt G (W u) (Ici u) u := by
    have hPd := (hPspec.2.1 u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
      (s := Ici u) (by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu.2)]
          with w hw hw'
        exact ⟨hu.1.trans hw, hw'.le⟩)
    have hCd : (C u).adjoint = -(C u) := by
      apply ContinuousLinearMap.ext
      intro e
      apply ext_inner_right ℝ
      intro w
      rw [ContinuousLinearMap.adjoint_inner_left, neg_apply, inner_neg_left]
      calc
        _ = inner ℝ (C u w) e := real_inner_comm _ _
        _ = -inner ℝ w (C u e) := hskew _ _ _
        _ = _ := congrArg Neg.neg (real_inner_comm _ _)
    have hUdiff := (contDiffOn_transportAlongRay act hskew hrB z).contDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨(hqi u hu).1, mem_univ _⟩)
    have hUd : DifferentiableAt ℝ U (q u) := hUdiff.differentiableAt (by simp)
    have hqd₁ : HasDerivAt (fun w : ℝ => s - r + w * d) d u := by
      simpa only [id_eq, one_mul] using ((hasDerivAt_id u).mul_const d).const_add (s - r)
    have hqd₂ : HasDerivAt (fun w : ℝ => (y - z) + w • v) v u := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id u).smul_const v).const_add (y - z)
    have hq' : HasDerivAt q (d, v) u := hqd₁.prodMk hqd₂
    let hAd : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
      ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
    have hAdj : HasDerivWithinAt (fun u => (P u).adjoint) ((P u).adjoint.comp (C u)) (Ici u) u := by
      refine (hAd.hasFDerivAt.comp_hasDerivWithinAt u hPd).congr_deriv ?_
      change ((-C u).comp (P u)).adjoint = _
      rw [ContinuousLinearMap.adjoint_comp, map_neg, hCd, neg_neg]
    refine (hAdj.clm_comp (hUd.hasFDerivAt.comp_hasDerivAt u hq').hasDerivWithinAt).congr_deriv ?_
    simp only [W, D, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_assoc]
    exact add_comm _ _
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg hrt.le ha₀
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hWd (u : ℝ) (hu : u ∈ Ico (0 : ℝ) 1) :
      ‖W u‖ ≤ 2 * ‖A‖ * (J + K) *
        (ρ * d / (q u).1 + ‖v‖ * (1 + 2 * ρ / Real.sqrt (q u).1)) := by
    let l := (q u).1
    let δ := (q u).2
    let F (j : Fin 2) := A (B (r + l) (torusProj (z + δ)) j)
    let X (j : Fin 2) := D u (0, Pi.single j 1) + (F j).comp (U (q u))
    have hl : l ∈ Ioo 0 (T - r) := (hqi u hu).1
    have hlt : r + l < t := (hqi u hu).2
    have hl₀ : 0 ≤ l := hl.1.le
    have hrl : r ≤ r + l := le_add_of_nonneg_right hl.1.le
    have hsub : Icc r (r + l) ⊆ Icc r t := Icc_subset_Icc_right hlt.le
    have ha' : IntervalIntegrable a volume r (r + l) :=
      (ha.mono hsub).intervalIntegrable_of_Icc hrl
    have hf' : IntervalIntegrable f volume r (r + l) :=
      (hf.mono hsub).intervalIntegrable_of_Icc hrl
    have hf₂' : IntervalIntegrable (fun w => f w ^ 2) volume r (r + l) :=
      ((hf.mono hsub).pow 2).intervalIntegrable_of_Icc hrl
    have hTime' w (hw : w ∈ Ioc r (r + l)) :=
      hTime w ⟨hw.1, hw.2.trans_lt hlt⟩
    have hCurv' w (hw : w ∈ Ioo r (r + l)) :=
      hCurv w ⟨hw.1, hw.2.trans hlt⟩
    have hJ' : (∫ w in r..(r + l), a w) ≤ J :=
      intervalIntegral.integral_mono_interval le_rfl hrl hlt.le
        (ae_restrict_of_forall_mem measurableSet_Ioc fun w hw => ha₀ w (Ioc_subset_Icc_self hw))
        (ha.intervalIntegrable_of_Icc hrt.le)
    have hJ₀' : 0 ≤ ∫ w in r..(r + l), a w :=
      intervalIntegral.integral_nonneg hrl (fun w hw => ha₀ w (hsub hw))
    have hK' : Real.sqrt (∫ w in r..(r + l), f w ^ 2) ≤ K :=
      Real.sqrt_le_sqrt (intervalIntegral.integral_mono_interval le_rfl hrl hlt.le
        (Eventually.of_forall fun _ => sq_nonneg _) ((hf.pow 2).intervalIntegrable_of_Icc hrt.le))
    have hδu : ‖δ‖ ≤ ρ := hδ u (Ico_subset_Icc_self hu)
    have hsmall (j : Fin 2) : |δ j| < Real.pi := by
      rw [← Real.norm_eq_abs]
      exact ((norm_le_pi_norm δ j).trans (hδu.trans (max_le hx hy))).trans_lt
        (by linarith [Real.pi_gt_three])
    have hsumδ : (∑ j : Fin 2, |δ j|) ≤ 2 * ρ :=
      (hsum δ).trans (mul_le_mul_of_nonneg_left hδu zero_le_two)
    have hTnorm : ‖D u (1, 0)‖ ≤ ‖A‖ * (2 * ρ * (l⁻¹ * J)) := by
      refine (norm_fderiv_transportAlongRay_lag_le_time_L1
        act hskew hrB z δ hl ha' hTime').trans ?_
      exact mul_le_mul_of_nonneg_left (mul_le_mul hsumδ
        (mul_le_mul_of_nonneg_left hJ' (inv_nonneg.mpr hl₀))
        (mul_nonneg (inv_nonneg.mpr hl₀) hJ₀') (by positivity)) hA₀
    have hsn (j : Fin 2) : ‖X j‖ ≤ ‖A‖ * (J + (2 * ρ / Real.sqrt l) * K) := by
      have hb := triangle_norm_spatial_variation_le S act hskew hBracket hrB z δ hl hsmall j
        (fun w hw => ha₀ w (hsub hw)) (fun w hw => hf₀ w (hsub hw))
        ha' hf' hf₂' hTime' hCurv'
      have hdiv : (∑ i : Fin 2, |δ i|) / Real.sqrt (3 * l) ≤ 2 * ρ / Real.sqrt l :=
        (div_le_div_of_nonneg_right hsumδ (Real.sqrt_nonneg _)).trans
          (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 hl.1)
            (Real.sqrt_le_sqrt (by linarith [hl.1])))
      exact hb.trans (mul_le_mul_of_nonneg_left
        (add_le_add hJ' (mul_le_mul hdiv hK' (Real.sqrt_nonneg _) (by positivity))) hA₀)
    have hBtime : r + l = s + u * d := by dsimp [l, q]; ring
    have hBspace : z + δ = y + u • v := by
      ext i
      simp only [δ, q, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hdir : (d, v) = d • ((1, 0) : ℝ × (Fin 2 → ℝ)) +
        ∑ j : Fin 2, v j • ((0, Pi.single j 1) : ℝ × (Fin 2 → ℝ)) := by
      apply Prod.ext
      · simp [Fin.sum_univ_two]
      · ext j
        fin_cases j <;> simp [Fin.sum_univ_two]
    -- The moving frame contributes the connection term of each spatial derivative.
    have heq : D u (d, v) + (C u).comp (U (q u)) =
        d • D u (1, 0) + ∑ j : Fin 2, v j • X j := by
      rw [hdir]
      simp only [X, C, F, connectionAlongRay, hBtime, hBspace, map_add, map_smul,
        Fin.sum_univ_two, ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, smul_add]
      abel
    have hsp : ‖∑ j : Fin 2, v j • X j‖ ≤
        (2 * ‖v‖) * (‖A‖ * (J + (2 * ρ / Real.sqrt l) * K)) := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ j : Fin 2, |v j| * (‖A‖ * (J + (2 * ρ / Real.sqrt l) * K)) := by
          apply Finset.sum_le_sum
          intro j _
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hsn j) (abs_nonneg _)
        _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hsum v) (by positivity)
    have hAdj : ‖(P u).adjoint‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map]
      exact hPnorm u (Ico_subset_Icc_self hu)
    calc
      ‖W u‖ ≤ ‖D u (d, v) + (C u).comp (U (q u))‖ :=
        ((P u).adjoint.opNorm_comp_le _).trans (mul_le_of_le_one_left (norm_nonneg _) hAdj)
      _ ≤ d * (‖A‖ * (2 * ρ * (l⁻¹ * J))) +
          (2 * ‖v‖) * (‖A‖ * (J + (2 * ρ / Real.sqrt l) * K)) := by
        rw [heq]
        refine (norm_add_le _ _).trans (add_le_add ?_ hsp)
        rw [norm_smul, Real.norm_of_nonneg hd.le]
        exact mul_le_mul_of_nonneg_left hTnorm hd.le
      _ ≤ _ := by
        have hJT : J ≤ J + K := le_add_of_nonneg_right hK
        have hKT : K ≤ J + K := le_add_of_nonneg_left hJ
        have htime := mul_le_mul_of_nonneg_left hJT (by positivity : 0 ≤ ρ * d / l)
        have hspace : J + (2 * ρ / Real.sqrt l) * K ≤
            (J + K) + (2 * ρ / Real.sqrt l) * (J + K) :=
          add_le_add hJT (mul_le_mul_of_nonneg_left hKT (by positivity))
        have hh := add_le_add htime (mul_le_mul_of_nonneg_left hspace (norm_nonneg v))
        have hh' := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2 * ‖A‖)
        convert hh' using 1 <;> ring
  have hG := triangle_norm_sub_le_of_derivative_bound (sub_pos.mpr hrs) hd hρ (norm_nonneg v)
    (show 0 ≤ 2 * ‖A‖ * (J + K) by positivity) hGc hGd hWd
  have hq₀ : q 0 = (s - r, y - z) := by simp [q]
  have hq₁ : q 1 = (t - r, x - z) := by
    apply Prod.ext
    · dsimp [q, d]
      ring
    · ext j
      simp only [q, v, Pi.add_apply, Pi.sub_apply, one_smul]
      ring
  have hP₀ : P 0 = ContinuousLinearMap.id ℝ E := hPspec.1
  have hP₁ : (P 1).comp (P 1).adjoint = ContinuousLinearMap.id ℝ E :=
    (transportAlongRay_adjoint_inverse act hskew hsB y v
      (lag := d) ⟨hd.le, sub_le_sub_right htT _⟩ h1).2
  have heq : (P 1).comp (G 1 - G 0) = direct - last.comp first := by
    simp only [G, hq₁, hq₀, hP₀, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.comp_assoc, hP₁]
    rfl
  rw [← heq]
  refine ((P 1).opNorm_comp_le _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (hPnorm 1 h1)).trans ?_)
  have ht' : s - r + d = t - r := by dsimp [d]; ring
  rw [ht'] at hG
  convert hG using 1
  dsimp only [d, v, J, K, A]
  ring

/-- Internal (L5065–5119). Integrate the conjugated endpoint section along the last edge
using `transportAlongRay_spec` and `transportAlongRay_adjoint_inverse`. Apply
`norm_deriv_transportAlongRay_lag_le_time_L1` and
`norm_covD_localizedRayTransportField_le_time_curvature_majorants_lagWalls`,
then transfer the time majorants with the stronger-curvature-norm estimates. -/
theorem exists_norm_transportAlongRay_triangle_defect_le
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hLie : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r s t T α : ℝ} (hr : 0 < r) (hrs : r < s), s < t → t ≤ T →
      α ∈ Icc (0 : ℝ) 1 →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
        (z y x : Fin 2 → ℝ),
        ‖x - z‖ ≤ (1 / 10 : ℝ) → ‖y - z‖ ≤ (1 / 10 : ℝ) → ‖x - y‖ ≤ (1 / 10 : ℝ) →
        let hrB := hB.1.continuousOn.mono
          (prod_mono (show Icc r T ⊆ Ioc 0 T from fun _ h => ⟨hr.trans_le h.1, h.2⟩)
            Subset.rfl)
        let hsB := hB.1.continuousOn.mono
          (prod_mono (show Icc s T ⊆ Ioc 0 T from fun _ h => ⟨(hr.trans hrs).trans_le h.1, h.2⟩)
            Subset.rfl)
        let direct := transportAlongRay act hskew hrB z (t - r) (x - z) 1
        let first := transportAlongRay act hskew hrB z (s - r) (y - z) 1
        let last := transportAlongRay act hskew hsB y (t - s) (x - y) 1
        let ρ := max ‖x - z‖ ‖y - z‖
        let Fweighted (u : ℝ) (w : Torus2) (i j : Fin 2) :=
          u ^ (-(1 - α) / 2) • curvature S (B u) w i j
        ENNReal.ofReal ‖direct - last.comp first‖ ≤
          ENNReal.ofReal (C * r ^ (-α / 2) *
            (ρ * Real.log ((t - r) / (s - r)) +
              ‖x - y‖ * (1 + ρ / Real.sqrt (t - s)))) * curvNorm S B Fweighted 0 T 1 := by
  obtain ⟨C₀, hC₀, hC⟩ := exists_timeConnection_L1_le_strongerCurvNorm_internal S
  let L := ‖act.toContinuousBilinearMap‖
  refine ⟨8 * (L + 1) * (C₀ + 1), by positivity, ?_⟩
  intro r s t T α hr hrs hst htT hα B hB z y x hx hy _hxy hrB hsB direct first last ρ Fweighted
  have hBracket (X Y : 𝔤) :
      act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
        (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
          (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X) :=
    ContinuousLinearMap.ext (hLie X Y)
  have hrt : r < t := hrs.trans hst
  have hsub : Icc r t ⊆ Ioc 0 T := fun _ hu => ⟨hr.trans_le hu.1, hu.2.trans htT⟩
  have hBt : IsYMFlowOn S (Icc r t) B :=
    ⟨hB.1.mono (prod_mono hsub Subset.rfl), fun u hu => hB.2 u (interior_mono hsub hu)⟩
  have hBr := hB.1.mono (prod_mono (show Icc r T ⊆ Ioc 0 T from
    fun _ hu => ⟨hr.trans_le hu.1, hu.2⟩) Subset.rfl)
  let a (u : ℝ) := ⨆ w : Torus2, ‖covDivCurvature S (B u) w‖
  let f (u : ℝ) := ⨆ w : Torus2, ‖curvature S (B u) w 0 1‖
  obtain ⟨hf₂, ha₂⟩ := hBt.continuous_energy_densities S hrt
  have haC : Continuous (fun p : Icc r t × Torus2 => ‖covDivCurvature S (B p.1) p.2‖) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using ha₂.sqrt
  have hfC : Continuous (fun p : Icc r t × Torus2 => ‖curvature S (B p.1) p.2 0 1‖) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using hf₂.sqrt
  obtain ⟨ha, ha_le, ha_eq⟩ :=
    triangle_continuous_sup (f := fun u w => ‖covDivCurvature S (B u) w‖) haC
  obtain ⟨hf, hf_le, hf_eq⟩ :=
    triangle_continuous_sup (f := fun u w => ‖curvature S (B u) w 0 1‖) hfC
  have ha₀ (u : ℝ) (hu : u ∈ Icc r t) : 0 ≤ a u :=
    (norm_nonneg _).trans (ha_le u hu 0)
  have hf₀ (u : ℝ) (hu : u ∈ Icc r t) : 0 ≤ f u :=
    (norm_nonneg _).trans (hf_le u hu 0)
  have hTime (u : ℝ) (hu : u ∈ Ioo r t) (w : Torus2) (j : Fin 2) :
      ‖deriv (fun v => B v w) u j‖ ≤ a u := by
    have hui : u ∈ interior (Icc r t) := by rwa [interior_Icc]
    rw [(hBt.2 u hui w).deriv]
    exact (PiLp.norm_apply_le _ j).trans
      ((norm_neg _).le.trans (ha_le u (Ioo_subset_Icc_self hu) w))
  have hCurv (u : ℝ) (hu : u ∈ Ioo r t) (w : Torus2) (i j : Fin 2) :
      ‖curvature S (B u) w i j‖ ≤ f u :=
    (triangle_norm_curvature_component_le S (B u) w i j).trans
      (hf_le u (Ioo_subset_Icc_self hu) w)
  let J := ∫ u in r..t, a u
  let K := Real.sqrt (∫ u in r..t, f u ^ 2)
  let N := curvNorm S B Fweighted 0 T 1
  let b := r ^ (-α / 2)
  let g := ρ * Real.log ((t - r) / (s - r)) +
    ‖x - y‖ * (1 + ρ / Real.sqrt (t - s))
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg hrt.le ha₀
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.rpow_nonneg hr.le _
  have hg : 0 ≤ g := by
    have hρ : 0 ≤ ρ := (norm_nonneg _).trans (le_max_left _ _)
    have hlog : 0 ≤ Real.log ((t - r) / (s - r)) :=
      Real.log_nonneg ((le_div_iff₀ (sub_pos.mpr hrs)).2 (by linarith))
    dsimp only [g]
    positivity
  have hJle : ENNReal.ofReal J ≤ ENNReal.ofReal (C₀ * b) * N := by
    rw [show ENNReal.ofReal J = ∫⁻ u in Icc r t, ENNReal.ofReal (a u) from
      triangle_integral_ofReal hrt.le ha ha₀]
    refine le_trans (le_of_eq (lintegral_congr_ae
      (ae_restrict_of_forall_mem measurableSet_Icc ha_eq))) ?_
    exact hC hr hrt.le htT hα hB
  have hKle : ENNReal.ofReal K ≤ ENNReal.ofReal b * N := by
    have hp : ContinuousOn (fun u => f u ^ 2) (Icc r t) := hf.pow 2
    dsimp only [K]
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg
      (intervalIntegral.integral_nonneg hrt.le fun _ _ => sq_nonneg _) (by norm_num),
      triangle_integral_ofReal hrt.le hp (fun u _ => sq_nonneg (f u))]
    refine le_trans ?_ (curvature_L2_le_strongerCurvNorm_internal S hr hrt.le htT hα B)
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    apply le_of_eq
    apply lintegral_congr_ae
    refine ae_restrict_of_forall_mem measurableSet_Icc fun u hu => ?_
    change ENNReal.ofReal (f u ^ 2) =
      (⨆ w, ENNReal.ofReal (twoFormNorm (curvature S (B u) w))) ^ (2 : ℝ)
    rw [show f u ^ (2 : ℕ) = f u ^ (2 : ℝ) by norm_cast,
      ← ENNReal.ofReal_rpow_of_nonneg (hf₀ u hu) (by norm_num), hf_eq u hu]
    simp_rw [twoFormNorm_curvature_eq_norm]
  have hsum : ENNReal.ofReal (J + K) ≤ ENNReal.ofReal ((C₀ + 1) * b) * N := by
    rw [ENNReal.ofReal_add hJ hK, add_mul, one_mul,
      ENNReal.ofReal_add (mul_nonneg hC₀.le hb) hb, add_mul]
    exact add_le_add hJle hKle
  have hreal : ‖direct - last.comp first‖ ≤ 8 * L * g * (J + K) :=
    triangle_transport_defect_le_of_majorants S act hskew hBracket hrs hst htT
      hBr hsB z y x hx hy ha hf ha₀ hf₀ hTime hCurv
  calc
    _ ≤ ENNReal.ofReal (8 * (L + 1) * g * (J + K)) := by
      apply ENNReal.ofReal_le_ofReal
      refine hreal.trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg hJ hK))
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by norm_num)) hg
    _ = ENNReal.ofReal (8 * (L + 1) * g) * ENNReal.ofReal (J + K) :=
      ENNReal.ofReal_mul (by positivity)
    _ ≤ ENNReal.ofReal (8 * (L + 1) * g) * (ENNReal.ofReal ((C₀ + 1) * b) * N) :=
      mul_le_mul_of_nonneg_left hsum zero_le
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      ring

end YangMillsGlobal.Proofs

end
