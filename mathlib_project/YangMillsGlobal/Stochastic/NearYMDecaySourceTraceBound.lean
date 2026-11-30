/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.StationaryMehlerSourceNorm

import YangMillsGlobal.Heat.StationaryMehlerNearYMProof
import YangMillsGlobal.Heat.StationaryMehlerQuadraticError
import YangMillsGlobal.Stochastic.NearYMDecayCutoffError
import YangMillsGlobal.Stochastic.NearYMDecaySignedModes
import YangMillsGlobal.Stochastic.NearYMDecayTransportError
import YangMillsGlobal.Stochastic.RefinedFluctuations

/-! # The terminal-integrated curvature trace at a fixed source point -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Compare the actual terminal-integrated trace with the signed Mehler modes
at each positive source point, using constants uniform in the source point. -/
theorem exists_neg_half_integral_terminalCurvatureTrace_le
    (S : YMHSetting n 𝔤 V) {χ : (Fin 2 → ℝ) → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχs : tsupport χ ⊆ {z | planeSq z ≤ (1 / 10 : ℝ) ^ 2})
    (hχ₁ : ∀ z, planeSq z ≤ (1 / 20 : ℝ) ^ 2 → χ z = 1)
    (hχN : ∀ z, |χ z| ≤ 1) :
    ∃ c K C U₀ : ℝ, 0 < c ∧ 0 < K ∧ 0 ≤ C ∧ 0 < U₀ ∧
      ∀ {U : ℝ≥0} {B : ℝ → Torus2 → OneFormVal 𝔤},
        IsYMFlowOn S (Icc 0 (U : ℝ)) B →
        ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
          IsCovHeatKernelCurv S S.bracket U B q → (U : ℝ) ≤ 1 → (U : ℝ) ≤ U₀ →
          ∀ {c₀ : ℝ},
            let Φ := (nearYangMillsCurvatureSize S U B).toReal
            let Υ := (nearYangMillsFlowNorm S U B).toReal
            (U : ℝ) * (1 + U * Φ) ^ 5 * Υ * (1 + U * Υ) ^ 5 ≤ c₀ → c₀ ≤ 1 →
            ∀ {a : ℝ}, a ∈ Ioo 0 (U : ℝ) → ∀ (y : Torus2),
              let τ := (U : ℝ) - a
              let L := ‖(S.bracket (curvature S (B a) y 0 1)).toContinuousLinearMap‖
              let e := stdOrthonormalBasis ℝ (OneFormVal 𝔤)
              (-(1 / 2)) * (∫ x : Torus2,
                ∑ j, inner ℝ (q a y U x (e j))
                  (curvatureHeatAction S.bracket (curvature S (B U) x)
                    (q a y U x (e j)))) ≤
                -(1 / (4 * Real.pi)) * L ^ 2 * Real.exp (2 * L * τ) +
                (Module.finrank ℝ (OneFormVal 𝔤) : ℝ) *
                  ((1 / (8 * Real.pi)) * (L ^ 2 + L / τ)) +
                (1 / 2) * (L * Real.exp (4 * L * τ) * Real.exp (-(c / U))) +
                C * Real.exp (K * U * Φ) ^ 2 *
                  (Φ * Real.exp (-(c / U)) + (Υ + Φ * (c₀ + (U : ℝ) ^ 10)) / τ) := by
  classical
  obtain ⟨hSupport, hNear, -⟩ := exists_stationaryMehler_nestedCutoff hχ hχs hχ₁
  obtain ⟨cCut, Ccut, hcCut, hCcut, hCut⟩ :=
    exists_abs_terminalCurvatureTrace_sub_cutoff_le S
      (show (0 : ℝ) < 1 / 40 by norm_num) hNear hχN
  obtain ⟨Ct, hCt, hTransport⟩ :=
    exists_abs_terminalCurvatureTrace_sub_transported_le S hχs hχN
  obtain ⟨cQuad, Kq, Cq, hcQuad, hKq, hCq, hQuadratic⟩ :=
    exists_abs_stationaryMehler_quadratic_sub_le S hχ hχs hχ₁ hχN
  obtain ⟨cMode, U₀, hcMode, hU₀, hMode⟩ :=
    exists_uniform_neg_half_integral_torus_mehler_trace_le
      (E := 𝔤) (ι := Fin (Module.finrank ℝ (OneFormVal 𝔤))) hχ.continuous hχN
      (fun z hz => hχs (subset_closure hz)) hχ₁
  let c := min cCut cMode
  let g := min cQuad (1 / 16 : ℝ)
  let Kb := 2 * ‖S.bracket.toContinuousBilinearMap‖
  let K := max Kq Kb
  let A := max Ct Cq
  let m := ((volume : Measure Torus2) univ).toReal
  let C := max (m * Ccut) (A * (Real.pi / g))
  have hg : 0 < g := lt_min hcQuad (by norm_num)
  have hA : 0 ≤ A := hCt.trans (le_max_left _ _)
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hC : 0 ≤ C := (mul_nonneg hm hCcut).trans (le_max_left _ _)
  refine ⟨c, K, C, U₀, lt_min hcCut hcMode, hKq.trans_le (le_max_left _ _), hC, hU₀, ?_⟩
  intro U B hB q hq hU₁ hUmode c₀ Φ Υ hSmall hc₀₁ a ha y τ L e
  obtain ⟨p, rfl⟩ := torusProj_surjective y
  let _ : CompleteSpace (OneFormVal 𝔤) := FiniteDimensional.complete ℝ (OneFormVal 𝔤)
  have hU : 0 < (U : ℝ) := ha.1.trans ha.2
  have hτ : 0 < τ := sub_pos.mpr ha.2
  have hτU : τ ≤ U := sub_le_self _ ha.1.le
  have hΦ : 0 ≤ Φ := ENNReal.toReal_nonneg
  have hΥ : 0 ≤ Υ := ENNReal.toReal_nonneg
  have hc₀ : 0 ≤ c₀ := (by positivity : 0 ≤ (U : ℝ) * (1 + U * Φ) ^ 5 * Υ *
    (1 + U * Υ) ^ 5).trans hSmall
  let lag : ℝ≥0 := ⟨τ, hτ.le⟩
  have hlag : a + (lag : ℝ) = U := add_sub_cancel _ _
  let X := curvature S (B a) (torusProj p) 0 1
  let T := S.bracket X
  let z (x : Torus2) := centredCellLift p x - p
  let Q (x : Torus2) := q a (torusProj p) U x
  let Ft (x : Torus2) := curvatureHeatAction S.bracket (curvature S (B U) x)
  let Fs := curvatureHeatAction S.bracket (curvature S (B a) (torusProj p))
  let M (w : Fin 2 → ℝ) := χ w • stationaryMehlerF T (S.inner_bracket_left X) lag w
  let trace (F : OneFormVal 𝔤 → OneFormVal 𝔤)
      (P : OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) : ℝ :=
    ∑ j, inner ℝ (P (e j)) (F (P (e j)))
  let actual (x : Torus2) := trace (Ft x) (Q x)
  let modelPlane (w : Fin 2 → ℝ) := trace Fs (M w)
  let model (x : Torus2) := modelPlane (z x)
  let E := Real.exp (K * U * Φ)
  let D := Ccut * Φ * E ^ 2 * Real.exp (-(c / U))
  let R := Υ + Φ * (c₀ + (U : ℝ) ^ 10)
  let W := A * E ^ 2 * R
  let G (x : Torus2) := (Real.exp (-(g * dist x (torusProj p) ^ 2 / τ)) / τ) ^ 2
  have hX : ‖X‖ ≤ Φ := norm_curvature01_le_enclosingCurvatureSize S hB hU
    ⟨ha.1.le, ha.2.le⟩ (torusProj p)
  have hFs (v : OneFormVal 𝔤) : Fs v = rotBlock T v := by
    exact curvAct_eq_rotBlock S S.bracket (B a) (torusProj p) v
  have hExpCut : Real.exp (-(cCut / U)) ≤ Real.exp (-(c / U)) := by
    dsimp only [c]
    gcongr
    exact min_le_left _ _
  have hExpMode : Real.exp (-(cMode / U)) ≤ Real.exp (-(c / U)) := by
    dsimp only [c]
    gcongr
    exact min_le_right _ _
  have hEb : Real.exp (Kb * U * Φ) ≤ E := by
    dsimp only [E, K]
    gcongr
    exact le_max_right _ _
  have hEq : Real.exp (Kq * U * Φ) ≤ E := by
    dsimp only [E, K]
    gcongr
    exact le_max_left _ _
  have hGaussian (k : ℝ) (hk : g ≤ k) (x : Torus2) :
      (Real.exp (-(k * dist x (torusProj p) ^ 2 / τ)) / τ) ^ 2 ≤ G x := by
    dsimp only [G]
    gcongr
  have hPoint (x : Torus2) :
      -(1 / 2) * actual x ≤ -(1 / 2) * model x + D + W * G x := by
    let hShift : IsYMFlowOn S (Icc 0 (lag : ℝ)) (fun t => B (a + t)) :=
      (hB.comp_const_add a).mono fun _r hr =>
        ⟨add_nonneg ha.1.le hr.1, (add_le_add le_rfl hr.2).trans_eq hlag⟩
    let P := transportAlongRay (oneFormDiagonalAction S.bracket)
      (oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left)
      (B := fun t => B (a + t)) (s := 0) (T := (lag : ℝ))
      hShift.1.continuousOn p lag (z x) 1
    let loc := χ (z x) • Q x
    let tr := P.adjoint.comp loc
    have h1 : |actual x - trace (Ft x) loc| ≤ D := by
      refine (hCut hB hq hU₁ ha p x).trans ?_
      change Ccut * Φ * Real.exp (Kb * U * Φ) ^ 2 * Real.exp (-(cCut / U)) ≤ D
      dsimp only [D]
      gcongr
    have h2 : |trace (Ft x) loc - trace Fs tr| ≤ A * E ^ 2 * Υ * G x := by
      refine (hTransport hB hq hU₁ ha p x).trans ?_
      change Ct * Υ * Real.exp (Kb * U * Φ) ^ 2 *
        (Real.exp (-‖x - torusProj p‖ ^ 2 / (16 * τ)) / τ) ^ 2 ≤ _
      rw [← dist_eq_norm, show -dist x (torusProj p) ^ 2 / (16 * τ) =
        -((1 / 16) * dist x (torusProj p) ^ 2 / τ) by field_simp [hτ.ne']]
      calc
        _ ≤ A * Υ * E ^ 2 * G x := by
          gcongr
          · exact le_max_left _ _
          · exact hGaussian _ (min_le_right _ _) x
        _ = _ := by ring
    have h3 : |trace Fs tr - model x| ≤ A * E ^ 2 * (Φ * (c₀ + (U : ℝ) ^ 10)) * G x := by
      have h := hQuadratic hB hq hU₁ hSmall hc₀₁ ha.1 (b := lag) hτ hlag.le p x
      dsimp only at h
      have hQ : q a (torusProj p) (a + (lag : ℝ)) x = Q x := by rw [hlag]
      rw [hQ] at h
      have h' : |trace Fs tr - model x| ≤
          Cq * ‖X‖ * (c₀ + (lag : ℝ) ^ 10) * Real.exp (Kq * U * Φ) ^ 2 *
            (Real.exp (-(cQuad * dist x (torusProj p) ^ 2 / lag)) / lag) ^ 2 := by
        simpa only [trace, model, modelPlane, tr, loc, ContinuousLinearMap.comp_smul,
          Fs, M, T, X, z, e, Φ, P] using h
      calc
        _ ≤ Cq * ‖X‖ * (c₀ + τ ^ 10) * Real.exp (Kq * U * Φ) ^ 2 *
              (Real.exp (-(cQuad * dist x (torusProj p) ^ 2 / τ)) / τ) ^ 2 := h'
        _ ≤ A * Φ * (c₀ + (U : ℝ) ^ 10) * E ^ 2 * G x := by
          gcongr
          · exact le_max_right _ _
          · exact hGaussian _ (min_le_left _ _) x
        _ = _ := by ring
    have hD : 0 ≤ D := by dsimp only [D]; positivity
    have hW : 0 ≤ W * G x := by dsimp only [W, G, R]; positivity
    dsimp only [W, R] at hW ⊢
    linarith only [(neg_le_abs (actual x - trace (Ft x) loc)).trans h1,
      (neg_le_abs (trace (Ft x) loc - trace Fs tr)).trans h2,
      (neg_le_abs (trace Fs tr - model x)).trans h3, hD, hW]
  have hQcont : Continuous Q :=
    (continuous_fundamentalSol_terminal_slice hq le_rfl).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id) :
        Continuous (fun x : Torus2 => (⟨a, ha⟩, (torusProj p, x)) :
          Torus2 → Ioo 0 (U : ℝ) × (Torus2 × Torus2)))
  have hFtcont : Continuous Ft :=
    (curvatureHeatAction S.bracket).continuous.comp
      ((continuous_curvature_on_torus_slab S hU (hB.1.of_le (by simp))).comp
        (continuous_const.prodMk continuous_id :
          Continuous (fun x : Torus2 => (⟨(U : ℝ), U.coe_nonneg, le_rfl⟩, x) :
            Torus2 → Icc 0 (U : ℝ) × Torus2)))
  have hActual : Integrable actual := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    apply continuous_finsetSum
    intro j _
    exact (hQcont.clm_apply continuous_const).inner
      (hFtcont.clm_apply (hQcont.clm_apply continuous_const))
  have hModelPlane : Continuous modelPlane := by
    apply continuous_finsetSum
    intro j _
    have hcol : Continuous (fun w => M w (e j)) :=
      hχ.continuous.smul (contDiff_stationaryMehlerF_column (S.inner_bracket_left X) τ
        (e j)).continuous
    exact hcol.inner (Fs.continuous.comp hcol)
  have hModelSupp : tsupport modelPlane ⊆ Metric.closedBall 0 (1 / 10) := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro w hw
    apply hSupport
    apply subset_closure
    exact fun hw' => hw (by simp [modelPlane, trace, M, hw'])
  have hModel : Integrable model :=
    (continuous_comp_centredCellLift_sub p hModelPlane hModelSupp).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hG : Integrable G := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    dsimp only [G]
    fun_prop
  have hIntegral : -(1 / 2) * (∫ x, actual x) ≤
      -(1 / 2) * (∫ x, model x) + m * D + W * (∫ x, G x) := by
    let f (x : Torus2) := -(1 / 2 : ℝ) * model x
    let d (_ : Torus2) := D
    let w (x : Torus2) := W * G x
    have hf : Integrable f := hModel.const_mul _
    have hd : Integrable d := integrable_const _
    have hw : Integrable w := hG.const_mul _
    calc
      _ = ∫ x, -(1 / 2) * actual x := (integral_const_mul _ _).symm
      _ ≤ ∫ x, (f + d + w) x :=
        integral_mono (hActual.const_mul _) ((hf.add hd).add hw) hPoint
      _ = (∫ x, (f + d) x) + ∫ x, w x := integral_add (hf.add hd) hw
      _ = ((∫ x, f x) + ∫ x, d x) + ∫ x, w x := congrArg (· + ∫ x, w x) (integral_add hf hd)
      _ = _ := by
        simp only [f, d, w, integral_const_mul, integral_const, smul_eq_mul, m]
        rfl
  have hW₀ : 0 ≤ W := by dsimp only [W, R]; positivity
  have hGbound : (∫ x, G x) ≤ (Real.pi / g) / τ := by
    rw [div_div]
    simpa only [G, dist_comm] using integral_sq_mehlerTorusGaussian_le hg hτ (torusProj p)
  have hDint : m * D ≤ C * E ^ 2 * (Φ * Real.exp (-(c / U))) := by
    calc
      _ = (m * Ccut) * E ^ 2 * (Φ * Real.exp (-(c / U))) := by dsimp only [D]; ring
      _ ≤ _ := by
        gcongr
        exact le_max_left _ _
  have hWint : W * (∫ x, G x) ≤ C * E ^ 2 * (R / τ) := by
    calc
      _ ≤ W * ((Real.pi / g) / τ) := mul_le_mul_of_nonneg_left hGbound hW₀
      _ = (A * (Real.pi / g)) * E ^ 2 * (R / τ) := by dsimp only [W]; ring
      _ ≤ _ := by
        gcongr
        exact le_max_right _ _
  have hSigned :
      -(1 / 2) * (∫ x, model x) ≤
        -(1 / (4 * Real.pi)) * L ^ 2 * Real.exp (2 * L * lag) +
        (Module.finrank ℝ (OneFormVal 𝔤) : ℝ) * ((1 / (8 * Real.pi)) * (L ^ 2 + L / lag)) +
        (1 / 2) * (L * Real.exp (4 * L * lag) * Real.exp (-(cMode / U))) := by
    simpa only [model, modelPlane, trace, hFs] using
      hMode (S.inner_bracket_left X) e p (τ := (lag : ℝ)) hτ hτU hUmode
  rw [show (lag : ℝ) = τ from rfl] at hSigned
  have hTail : (1 / 2) * (L * Real.exp (4 * L * τ) * Real.exp (-(cMode / U))) ≤
      (1 / 2) * (L * Real.exp (4 * L * τ) * Real.exp (-(c / U))) := by
    have hL : 0 ≤ L := norm_nonneg _
    gcongr
  change -(1 / 2) * (∫ x, actual x) ≤ _ + _ + _ + C * E ^ 2 * (_ + R / τ)
  rw [mul_add]
  linarith only [hIntegral, hSigned, hDint, hWint, hTail]

end YangMillsGlobal.Proofs
