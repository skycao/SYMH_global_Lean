/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalRestartKernelTerminalVariation
public import YangMillsGlobal.Stochastic.CylindricalRestartRawKernelJets

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import YangMillsGlobal.Heat.CurvatureKernelBounds
import YangMillsGlobal.Heat.CovariantLpContraction
import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Heat.KernelRowRegularity
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Stochastic.CylindricalKernelTerminalRegulator
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Uniform spatial variation of the regularized restart kernel -/

public section

open MeasureTheory Set
open scoped NNReal

namespace YangMillsGlobal

local instance : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

private abbrev RestartSpatialLift := Fin 2 → ℝ

private noncomputable def restartSpatialCell : Set RestartSpatialLift :=
  Icc (0 : RestartSpatialLift) (fun _ => 2 * Real.pi)

private noncomputable def restartSpatialCellLift (x : Torus2) : RestartSpatialLift :=
  fun j => (AddCircle.equivIco (2 * Real.pi) 0 (x j) : ℝ)

private theorem restartSpatialCellLift_mem (x : Torus2) :
    restartSpatialCellLift x ∈ restartSpatialCell := by
  refine ⟨?_, ?_⟩
  · intro j
    change 0 ≤ (AddCircle.equivIco (2 * Real.pi) 0 (x j) : ℝ)
    exact (AddCircle.equivIco (2 * Real.pi) 0 (x j)).property.1
  · intro j
    change (AddCircle.equivIco (2 * Real.pi) 0 (x j) : ℝ) ≤ 2 * Real.pi
    have hh : (AddCircle.equivIco (2 * Real.pi) 0 (x j) : ℝ) <
        (0 : ℝ) + 2 * Real.pi :=
      (AddCircle.equivIco (2 * Real.pi) 0 (x j)).property.2
    simpa only [zero_add] using hh.le

private theorem torusProj_restartSpatialCellLift (x : Torus2) :
    torusProj (restartSpatialCellLift x) = x := by
  funext j
  exact AddCircle.coe_equivIco

private theorem norm_integral_comp_le_of_restart_heat_mass
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A B : Torus2 → E →L[ℝ] E} {r C G : ℝ} (hr : 0 < r)
    (hC : 0 ≤ C) (y : Torus2)
    (hA : ∀ z, ‖A z‖ ≤ C)
    (hB : ∀ z, ‖B z‖ ≤ G * torusHeatKernel r (z - y)) :
    ‖∫ z, (A z).comp (B z)‖ ≤ C * G := by
  have hheat : Continuous (fun z => torusHeatKernel r (z - y)) :=
    (continuous_torusHeatKernel hr).comp (continuous_id.sub continuous_const)
  have hI : Integrable (fun z => (C * G) * torusHeatKernel r (z - y)) volume :=
    (hheat.const_mul (C * G)).integrable_of_hasCompactSupport (.of_compactSpace _)
  calc
    _ ≤ ∫ z, (C * G) * torusHeatKernel r (z - y) := by
      apply norm_integral_le_of_norm_le hI
      exact Filter.Eventually.of_forall fun z => calc
        ‖(A z).comp (B z)‖ ≤ ‖A z‖ * ‖B z‖ := (A z).opNorm_comp_le (B z)
        _ ≤ C * (G * torusHeatKernel r (z - y)) :=
          mul_le_mul (hA z) (hB z) (norm_nonneg _) hC
        _ = _ := by rw [mul_assoc]
    _ = C * G := by
      rw [integral_const_mul, integral_sub_right_eq_self (torusHeatKernel r) y,
        integral_torusHeatKernel hr, mul_one]

private theorem exists_restart_curvature_heat_majorant
    {n : ℕ} {𝔤 V : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) :
    ∃ G : ℝ≥0, ∀ s m, 0 < s → s < m → m ≤ T → ∀ y z,
      ‖q s y m z‖ ≤ (G : ℝ) * torusHeatKernel (m - s) (z - y) := by
  let F (r : ℝ) := ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
  have hLift : Continuous
      (fun p : Icc 0 T × Torus2 => curvature S (B p.1) p.2 0 1) :=
    continuous_torusLift_slab (f := fun r z => curvature S (B r) z 0 1)
      (contDiffOn_curvature S hT (m := 0) (hB.1.of_le (by simp))).continuousOn
  let curv : C(Icc 0 T × Torus2, 𝔤) := ⟨_, hLift⟩
  have hFcont : ContinuousOn F (Icc 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert curv.curry.continuous.norm using 1
    funext t
    exact (ContinuousMap.norm_eq_iSup_norm (curv.curry t)).symm
  have hF : IntervalIntegrable F volume 0 T := hFcont.intervalIntegrable_of_Icc hT.le
  let G : ℝ≥0 := ⟨Real.exp
    (2 * ‖S.bracket.toContinuousBilinearMap‖ * ∫ r in 0..T, F r),
    (Real.exp_pos _).le⟩
  have hB' : IsYMFlowOn S (Ioc 0 T) B :=
    ⟨hB.1.mono (fun _ h => ⟨Ioc_subset_Icc_self h.1, h.2⟩),
      fun t ht x => hB.2 t (interior_mono Ioc_subset_Icc_self ht) x⟩
  refine ⟨G, ?_⟩
  intro s m hs hsm hm y z
  refine (Proofs.norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel
    S hB' hq hs hsm hm y z).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (torusHeatKernel_pos (sub_pos.mpr hsm) _).le
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact intervalIntegral.integral_mono_interval hs.le hsm.le hm
    (Filter.Eventually.of_forall fun r => Real.iSup_nonneg fun _ => norm_nonneg _) hF

private theorem exists_restartIntermediateKernel_spatial_lipschitz
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {Lop : ℝ → (Torus2 → W) → Torus2 → W}
    {T : ℝ} {q : ℝ → Torus2 → ℝ → Torus2 → W →L[ℝ] W}
    (hq : IsFundamentalSolOn Lop T q)
    {ε : ℝ} (hε : 0 < ε) (hεT : ε ^ 2 < T) :
    ∃ L : ℝ≥0, ∀ b, b ∈ Icc (ε ^ 2) T → ∀ z ξ ξ',
      ξ ∈ restartSpatialCell → ξ' ∈ restartSpatialCell →
      ‖q (ε ^ 2 / 4) z b (torusProj ξ) - q (ε ^ 2 / 4) z b (torusProj ξ')‖ ≤
        (L : ℝ) * ‖ξ - ξ'‖ := by
  obtain ⟨L, hL⟩ := Proofs.exists_lipschitzOnWith_fundamentalSol_lift
    (T := T) (a := ε ^ 2 / 8) (b := ε ^ 2 / 4) (c := ε ^ 2) (d := T) hq
    (div_pos (sq_pos_of_pos hε) (by norm_num))
    (by nlinarith [sq_pos_of_pos hε])
    (by nlinarith [sq_pos_of_pos hε]) hεT le_rfl
    isCompact_Icc isCompact_Icc (convex_Icc _ _) (convex_Icc _ _)
  let cell := restartSpatialCell
  let f (p : ℝ × RestartSpatialLift × ℝ × RestartSpatialLift) :=
    q p.1 (torusProj p.2.1) p.2.2.1 (torusProj p.2.2.2)
  refine ⟨L, ?_⟩
  intro b hb z ξ ξ' hξ hξ'
  let η := restartSpatialCellLift z
  have hη := restartSpatialCellLift_mem z
  have hηproj := torusProj_restartSpatialCellLift z
  have hr : ε ^ 2 / 4 ∈ Icc (ε ^ 2 / 8) (ε ^ 2 / 4) := by
    constructor
    · nlinarith [sq_nonneg ε]
    · rfl
  let p : ℝ × RestartSpatialLift × ℝ × RestartSpatialLift :=
    (ε ^ 2 / 4, η, b, ξ)
  let p' : ℝ × RestartSpatialLift × ℝ × RestartSpatialLift :=
    (ε ^ 2 / 4, η, b, ξ')
  have hp : p ∈ Icc (ε ^ 2 / 8) (ε ^ 2 / 4) ×ˢ cell ×ˢ Icc (ε ^ 2) T ×ˢ cell :=
    ⟨hr, hη, hb, hξ⟩
  have hp' : p' ∈ Icc (ε ^ 2 / 8) (ε ^ 2 / 4) ×ˢ cell ×ˢ Icc (ε ^ 2) T ×ˢ cell :=
    ⟨hr, hη, hb, hξ'⟩
  have hdist : dist p p' = ‖ξ - ξ'‖ := by
    simp [p, p', dist_eq_norm]
  have h := hL.dist_le_mul p hp p' hp'
  rw [dist_eq_norm] at h
  change ‖f p - f p'‖ ≤ (L : ℝ) * dist p p' at h
  rw [hdist] at h
  simp only [f, p, p'] at h
  rw [hηproj] at h
  exact h

/-- The actual physically regulated restart kernel has a spatial Lipschitz
bound uniform in every positive source time and every terminal time. The
estimate is stated on coordinate lifts in one period cell. -/
theorem exists_restartZeroExtendedRegularizedKernel_spatial_lipschitz
    {n : ℕ} {𝔤 V : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ≥0, ∀ s, 0 < s → ∀ b, b ∈ Icc 0 T → ∀ y (ξ ξ' : Fin 2 → ℝ),
      ξ ∈ Icc (0 : Fin 2 → ℝ) (fun _ => 2 * Real.pi) →
      ξ' ∈ Icc (0 : Fin 2 → ℝ) (fun _ => 2 * Real.pi) →
      ‖restartZeroExtendedRegularizedKernel q ρ ε b (torusProj ξ) s y -
        restartZeroExtendedRegularizedKernel q ρ ε b (torusProj ξ') s y‖ ≤
        (D : ℝ) * ‖ξ - ξ'‖ := by
  by_cases hεT : ε ^ 2 < T
  · obtain ⟨Lq, hLq⟩ := exists_restartIntermediateKernel_spatial_lipschitz
      (show IsFundamentalSolOn (fun t => covLapCurv S S.bracket (B t)) T q from hq) hε hεT
    obtain ⟨G, hG⟩ := exists_restart_curvature_heat_majorant S hT hB hq
    obtain ⟨Lρ, hLρ⟩ := exists_lipschitzOnWith_deriv_rhoEps_joint
      (ε₀ := ε) (ε₁ := ε) (a := 0) (b := T) hρ hε
    let w := deriv (rhoEps ρ ε)
    have hw0 : w 0 = 0 := by
      exact deriv_rhoEps_eq_zero_of_mem_Icc hρ hε ⟨le_rfl, sq_nonneg _⟩
    let W : ℝ≥0 := Lρ * T.toNNReal
    have hWcoe : (W : ℝ) = (Lρ : ℝ) * T := by
      simp only [W, NNReal.coe_mul]
      rw [Real.coe_toNNReal _ hT.le]
    have hwBound (t : ℝ) (ht : t ∈ Icc 0 T) : |w t| ≤ (W : ℝ) := by
      have h₀ : (ε, (0 : ℝ)) ∈ Icc ε ε ×ˢ Icc (0 : ℝ) T :=
        ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, hT.le⟩⟩
      have ht' : (ε, t) ∈ Icc ε ε ×ˢ Icc (0 : ℝ) T :=
        ⟨⟨le_rfl, le_rfl⟩, ht⟩
      have h := hLρ.dist_le_mul (ε, (0 : ℝ)) h₀ (ε, t) ht'
      have h' : |w t - w 0| ≤ (Lρ : ℝ) * |t| := by
        simpa [w, Prod.dist_eq, Real.dist_eq, abs_sub_comm] using h
      rw [hw0, sub_zero, abs_of_nonneg ht.1] at h'
      rw [hWcoe]
      exact h'.trans (mul_le_mul_of_nonneg_left ht.2 Lρ.coe_nonneg)
    let δ : ℝ := ε ^ 2
    let r₀ : ℝ := δ / 8
    let r : ℝ := δ / 4
    let X : Type := {a : ℝ × RestartSpatialLift //
      a.1 ∈ Icc (δ + r) T ∧ a.2 ∈ restartSpatialCell}
    have hδpos : 0 < δ := by dsimp [δ]; positivity
    have hr0pos : 0 < r₀ := by dsimp [r₀, δ]; positivity
    have hr0T : r₀ ≤ T := by dsimp [r₀, δ]; linarith [hεT]
    let ufun (a : X) : Icc r₀ T := ⟨a.1.1 - δ, by
      constructor
      · have ha := a.property.1.1
        dsimp [r₀, r, δ] at ha ⊢
        nlinarith [ha]
      · have ha := a.property.1.2
        dsimp [δ] at ha ⊢
        nlinarith [ha, sq_nonneg ε]⟩
    let bfun (a : X) : Icc r₀ T := ⟨a.1.1, by
      constructor
      · have ha := a.property.1.1
        dsimp [r₀, r, δ] at ha ⊢
        nlinarith [ha]
      · exact a.property.1.2⟩
    let xfun (a : X) : RestartSpatialLift := a.1.2
    have huLip : LipschitzWith 1 ufun := by
      refine LipschitzWith.of_dist_le_mul fun a a' => ?_
      change dist (a.1.1 - δ) (a'.1.1 - δ) ≤ (1 : ℝ≥0) * dist a a'
      have hshift : dist (a.1.1 - δ) (a'.1.1 - δ) =
          dist a.1.1 a'.1.1 := by
        rw [Real.dist_eq, Real.dist_eq]
        congr 1
        ring
      rw [Subtype.dist_eq, hshift, Prod.dist_eq]
      simpa only [NNReal.coe_one, one_mul] using
        (le_max_left (dist a.1.1 a'.1.1) (dist a.1.2 a'.1.2))
    have hbLip : LipschitzWith 1 bfun := by
      refine LipschitzWith.of_dist_le_mul fun a a' => ?_
      change dist a.1.1 a'.1.1 ≤ (1 : ℝ≥0) * dist a a'
      rw [Subtype.dist_eq, Prod.dist_eq]
      simpa only [NNReal.coe_one, one_mul] using
        (le_max_left (dist a.1.1 a'.1.1) (dist a.1.2 a'.1.2))
    have hxLip : LipschitzWith 1 xfun := by
      refine LipschitzWith.of_dist_le_mul fun a a' => ?_
      change dist a.1.2 a'.1.2 ≤ (1 : ℝ≥0) * dist a a'
      rw [Subtype.dist_eq, Prod.dist_eq]
      simpa only [NNReal.coe_one, one_mul] using
        (le_max_right (dist a.1.1 a'.1.1) (dist a.1.2 a'.1.2))
    have hgap (a : X) : (ufun a : ℝ) + δ ≤ (bfun a : ℝ) := by
      dsimp [ufun, bfun]
      ring_nf
      exact le_rfl
    have hcell (a : X) (j : Fin 2) : xfun a j ∈ Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨(a.property.2).1 j, (a.property.2).2 j⟩
    obtain ⟨_, Dhi, _, hDhi⟩ := exists_regularizedCovariantHeatKernel_bounds
      (show IsFundamentalSolOn (fun t => covLapCurv S S.bracket (B t)) T q from hq)
      hρ ε hr0pos hr0T (sq_pos_of_pos hε)
      ufun bfun xfun hgap hcell 1 1 hbLip hxLip
    let D : ℝ≥0 := max Dhi (W * Lq * G)
    refine ⟨D, ?_⟩
    intro s hs b hb y ξ ξ' hξ hξ'
    by_cases hlag : δ ≤ b - s
    · have hsb : s < b := by
        dsimp [δ] at hlag
        linarith [sq_pos_of_pos hε]
      by_cases hhigh : r ≤ s
      · have hbI : b ∈ Icc (δ + r) T := by
          constructor
          · linarith [hlag, hhigh]
          · exact hb.2
        let a : X := ⟨(b, ξ), ⟨hbI, hξ⟩⟩
        let a' : X := ⟨(b, ξ'), ⟨hbI, hξ'⟩⟩
        have hsrc : s ∈ Ioc r₀ (min (ufun a : ℝ) (ufun a' : ℝ)) := by
          have hlow : r₀ < s := by
            have hr0r : r₀ < r := by
              dsimp [r₀, r, δ]
              nlinarith [sq_pos_of_pos hε]
            exact hr0r.trans_le hhigh
          have hu : (ufun a : ℝ) = b - δ := by simp [a, ufun, δ]
          have hmin : min (ufun a : ℝ) (ufun a' : ℝ) = b - δ := by
            simp [a, a', ufun, δ, min_self]
          rw [hmin]
          constructor
          · exact hlow
          · dsimp [δ] at hlag
            linarith
        have hdist : dist a a' = ‖ξ - ξ'‖ := by
          rw [Subtype.dist_eq]
          simp only [a, a']
          rw [dist_prod_same_left, dist_eq_norm]
        have h := hDhi a a' s hsrc y
        have hDhi_le_D : (Dhi : ℝ) ≤ (D : ℝ) := by
          exact_mod_cast (show Dhi ≤ D from le_max_left _ _)
        rw [restartZeroExtendedRegularizedKernel, restartZeroExtendedRegularizedKernel,
          ite_eq_left hsb, ite_eq_left hsb]
        have hreg : ‖regularizedCovariantHeatKernel q ρ ε b (torusProj ξ) s y -
            regularizedCovariantHeatKernel q ρ ε b (torusProj ξ') s y‖ ≤
              (Dhi : ℝ) * ‖ξ - ξ'‖ := by
          simpa [a, a', bfun, xfun, hdist, dist_eq_norm] using h
        exact hreg.trans
          (mul_le_mul_of_nonneg_right hDhi_le_D (norm_nonneg _))
      · have hlow : 0 < s := hs
        have hsR : s < r := lt_of_not_ge hhigh
        have hrb : r < b := by
          have hrd : r < δ := by
            dsimp [r, δ]
            nlinarith [sq_pos_of_pos hε]
          linarith
        have hbδ : b ∈ Icc (ε ^ 2) T := by
          constructor
          · dsimp [δ] at hlag
            linarith
          · exact hb.2
        have hcomp (x : Torus2) :
            q s y b x = ∫ z, (q r z b x).comp (q s y r z) := by
          let hB' : IsYMFlowOn S (Ioc 0 T) B :=
            ⟨hB.1.mono (fun _ h => ⟨Ioc_subset_Icc_self h.1, h.2⟩),
              fun t ht x => hB.2 t (interior_mono Ioc_subset_Icc_self ht) x⟩
          exact Proofs.isCovHeatKernelCurv_bracket_comp S hB' hq hlow hsR hrb hb.2 y x
        have hrow (x : Torus2) : Continuous (fun z => q r z b x) :=
          (Proofs.continuous_fundamentalSol_spatial_pair_lp hq (by dsimp [r, δ]; positivity)
            hrb hb.2).comp (continuous_id.prodMk continuous_const)
        have hcol : Continuous (fun z => q s y r z) :=
          (Proofs.continuous_fundamentalSol_spatial_pair_lp hq hlow hsR (by
            dsimp [r, δ]
            linarith [hεT])).comp (continuous_const.prodMk continuous_id)
        have hI (x : Torus2) : Integrable (fun z => (q r z b x).comp (q s y r z)) volume :=
          ((hrow x).clm_comp hcol).integrable_of_hasCompactSupport (.of_compactSpace _)
        have hDiff : q s y b (torusProj ξ) - q s y b (torusProj ξ') =
            ∫ z, (q r z b (torusProj ξ) - q r z b (torusProj ξ')).comp (q s y r z) := by
          rw [hcomp (torusProj ξ), hcomp (torusProj ξ'),
            ← integral_sub (hI (torusProj ξ)) (hI (torusProj ξ'))]
          simp_rw [← ContinuousLinearMap.sub_comp]
        have hqDiff : ‖q s y b (torusProj ξ) - q s y b (torusProj ξ')‖ ≤
            (Lq : ℝ) * ‖ξ - ξ'‖ * (G : ℝ) := by
          rw [hDiff]
          apply norm_integral_comp_le_of_restart_heat_mass (sub_pos.mpr hsR)
            (mul_nonneg Lq.coe_nonneg (norm_nonneg _)) y
          · intro z
            exact hLq b hbδ z ξ ξ' hξ hξ'
          · intro z
            exact hG s r hlow hsR (by dsimp [r, δ]; linarith [hεT]) y z
        have hlagmem : b - s ∈ Icc (0 : ℝ) T := by
          constructor
          · exact sub_nonneg.mpr hsb.le
          · linarith [hb.2, hs]
        have hspatial :
            ‖restartZeroExtendedRegularizedKernel q ρ ε b (torusProj ξ) s y -
              restartZeroExtendedRegularizedKernel q ρ ε b (torusProj ξ') s y‖ ≤
                (W : ℝ) * ((Lq : ℝ) * (G : ℝ) * ‖ξ - ξ'‖) := by
          have hreg₁ : restartZeroExtendedRegularizedKernel q ρ ε b (torusProj ξ) s y =
              w (b - s) • q s y b (torusProj ξ) := by
            simp [restartZeroExtendedRegularizedKernel, hsb, regularizedCovariantHeatKernel, w]
          have hreg₂ : restartZeroExtendedRegularizedKernel q ρ ε b (torusProj ξ') s y =
              w (b - s) • q s y b (torusProj ξ') := by
            simp [restartZeroExtendedRegularizedKernel, hsb, regularizedCovariantHeatKernel, w]
          rw [hreg₁, hreg₂, ← smul_sub, norm_smul, Real.norm_eq_abs]
          calc
            |w (b - s)| * ‖q s y b (torusProj ξ) - q s y b (torusProj ξ')‖ ≤
                (W : ℝ) * ((Lq : ℝ) * (G : ℝ) * ‖ξ - ξ'‖) := by
              apply mul_le_mul (hwBound (b - s) hlagmem) ?_ (norm_nonneg _) ?_
              · exact hqDiff.trans_eq (by ring)
              · exact (abs_nonneg _).trans (hwBound (b - s) hlagmem)
            _ = _ := rfl
        have hcoef : (W : ℝ) * (Lq : ℝ) * (G : ℝ) ≤ (D : ℝ) := by
          exact_mod_cast (show W * Lq * G ≤ D from le_max_right _ _)
        calc
          _ ≤ (W : ℝ) * ((Lq : ℝ) * (G : ℝ) * ‖ξ - ξ'‖) := hspatial
          _ = ((W : ℝ) * (Lq : ℝ) * (G : ℝ)) * ‖ξ - ξ'‖ := by ring
          _ ≤ (D : ℝ) * ‖ξ - ξ'‖ :=
            mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
    · have hlt : b - s < ε ^ 2 := by
        dsimp [δ] at hlag
        exact not_le.mp hlag
      rw [restartZeroExtendedRegularizedKernel_eq_zero_of_lag_lt hρ hε hlt,
        restartZeroExtendedRegularizedKernel_eq_zero_of_lag_lt hρ hε hlt]
      simp only [sub_self, norm_zero]
      exact mul_nonneg D.coe_nonneg (norm_nonneg _)
  · refine ⟨0, ?_⟩
    intro s hs b hb y ξ ξ' hξ hξ'
    have hzero (x : Torus2) :
        restartZeroExtendedRegularizedKernel q ρ ε b x s y = 0 := by
      by_cases hsb : s < b
      · apply restartZeroExtendedRegularizedKernel_eq_zero_of_lag_lt hρ hε
        have hTε : T ≤ ε ^ 2 := le_of_not_gt hεT
        linarith [hb.2, hs]
      · simp [restartZeroExtendedRegularizedKernel, hsb]
    rw [hzero, hzero]
    simp only [sub_self, norm_zero]
    exact mul_nonneg (by simp : (0 : ℝ) ≤ (0 : ℝ)) (norm_nonneg _)

end YangMillsGlobal

end
