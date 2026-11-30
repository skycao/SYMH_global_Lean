/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffEnhancementDefs
public import YangMillsGlobal.Heat.KernelCurvatureDifference
public import YangMillsGlobal.Heat.KernelUniqueness
public import YangMillsGlobal.Heat.LocalizedRayTransport
public import YangMillsGlobal.Stochastic.CylindricalKernelLimit
public import YangMillsGlobal.Stochastic.CylindricalTimeLocalization
public import YangMillsGlobal.YMFlow.Bracket
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Real.Pi.Bounds
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CovariantGradientLocalization
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvatureNormTransfers
import YangMillsGlobal.Heat.ParametrixCurvatureLeadingValue
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.TimeReflectionCurvatureNorm
import YangMillsGlobal.Heat.TransportInverse
import YangMillsGlobal.LocalTheory.WeightedSchauder
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.Stochastic.TransportedFlatBandCovariance
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Deterministic row comparisons for the cutoff covariance -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Internal (#106). Testing the difference of two deterministic matrix rows is the
adjoint of the kernel difference on the common time window. -/
theorem norm_cutoffVariance_row_sub_le
    (A B : ℝ → Torus2 → E →L[ℝ] E) (j : Fin (Module.finrank ℝ E))
    {s t : ℝ} (y : Torus2) :
    ‖cylindricalKernelRowOn A j 0 t (s, y) - cylindricalKernelRowOn B j 0 t (s, y)‖ ≤
      (Ioc 0 t).indicator (fun s => ‖A s y - B s y‖) s := by
  let e := stdOrthonormalBasis ℝ E
  by_cases hs : s ∈ Ioc 0 t
  · have hz : (s, y) ∈ Prod.fst ⁻¹' Ioc 0 t := hs
    simp only [cylindricalKernelRowOn, indicator_of_mem hz, indicator_of_mem hs,
      cylindricalKernelRow_eq_adjoint]
    change ‖(A s y).adjoint (e j) - (B s y).adjoint (e j)‖ ≤ _
    rw [← sub_apply, ← map_sub]
    simpa only [e.norm_eq_one, mul_one, ContinuousLinearMap.adjoint.norm_map] using
      ((A s y - B s y).adjoint.le_opNorm (e j))
  · have hz : (s, y) ∉ Prod.fst ⁻¹' Ioc 0 t := hs
    simp [cylindricalKernelRowOn, indicator_of_notMem hz, indicator_of_notMem hs]

/-- Internal (#106). The same isometric transport on the two flat rows cancels in
their tested covariance. The two errors are measured in operator norm. -/
theorem abs_cutoffVariance_tested_row_sub_le (A B R : E →L[ℝ] E) (a b : ℝ)
    (hR : R.comp R.adjoint = ContinuousLinearMap.id ℝ E) (u v : E) :
    |inner ℝ (A.adjoint u) (B.adjoint v) - (a * b) * inner ℝ u v| ≤
      (‖A - a • R‖ * ‖B‖ + ‖a • R‖ * ‖B - b • R‖) * (‖u‖ * ‖v‖) := by
  have hrv : R (R.adjoint v) = v := congrArg (fun L : E →L[ℝ] E => L v) hR
  have hFlat : inner ℝ ((a • R).adjoint u) ((b • R).adjoint v) =
      (a * b) * inner ℝ u v := by
    rw [adjoint_real_smul_apply, adjoint_real_smul_apply, real_inner_smul_left,
      real_inner_smul_right, R.adjoint_inner_left, hrv]
    ring
  have hSplit : inner ℝ (A.adjoint u) (B.adjoint v) - (a * b) * inner ℝ u v =
      inner ℝ ((A - a • R).adjoint u) (B.adjoint v) +
        inner ℝ ((a • R).adjoint u) ((B - b • R).adjoint v) := by
    rw [← hFlat]
    simp only [map_sub, sub_apply, inner_sub_left, inner_sub_right]
    ring
  have h (P Q : E →L[ℝ] E) :
      |inner ℝ (P.adjoint u) (Q.adjoint v)| ≤ ‖P‖ * ‖Q‖ * (‖u‖ * ‖v‖) := calc
    _ ≤ ‖P.adjoint u‖ * ‖Q.adjoint v‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖P.adjoint‖ * ‖u‖) * (‖Q.adjoint‖ * ‖v‖) :=
      mul_le_mul (P.adjoint.le_opNorm _) (Q.adjoint.le_opNorm _) (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [ContinuousLinearMap.adjoint.norm_map, ContinuousLinearMap.adjoint.norm_map]
      ring
  rw [hSplit, add_mul]
  exact (abs_add_le ..).trans (add_le_add (h _ _) (h _ _))

/-- Internal (#106). Integrating a Gaussian row comparison over one lag band
removes both powers of the band scale from the row's (L^2) norm. -/
theorem lintegral_sq_cutoffVariance_row_sub_le
    (A B : ℝ → Torus2 → E →L[ℝ] E) (j : Fin (Module.finrank ℝ E))
    {t N c M : ℝ} (hN : 0 < N) (hc : 0 < c) (x : Torus2)
    (hAB : ∀ s ∈ Ioc 0 t, ∀ y,
      ‖A s y - B s y‖ ≤ M * N ^ 2 * (Icc (1 / 16 : ℝ) 16).indicator
        (fun _ => Real.exp (-(c * N ^ 2 * dist x y ^ 2))) (N ^ 2 * (t - s))) :
    (∫⁻ z : ℝ × Torus2,
      ‖cylindricalKernelRowOn A j 0 t z - cylindricalKernelRowOn B j 0 t z‖ₑ ^ (2 : ℕ)) ≤
        ENNReal.ofReal ((16 * Real.pi / c) * M ^ 2) := by
  let W := Icc (t - 16 / N ^ 2) t
  let g (y : Torus2) := Real.exp (-(c * N ^ 2 * dist x y ^ 2)) ^ (2 : ℕ)
  let R (z : ℝ × Torus2) := cylindricalKernelRowOn A j 0 t z - cylindricalKernelRowOn B j 0 t z
  let D := (M * N ^ 2) ^ 2
  let C := Real.pi / (c * N ^ 2)
  obtain ⟨hg, hbound, _⟩ := integral_exp_neg_mul_dist_sq_rpow_le hc
    (by norm_num : (0 : ℝ) < 2) hN x
  have hKg : (∫⁻ y : Torus2, ENNReal.ofReal (D * g y)) ≤ ENNReal.ofReal (D * C) := by
    have hg' : Integrable g := by simpa only [g, Real.rpow_two] using hg
    have hD : 0 ≤ D := sq_nonneg _
    rw [← ofReal_integral_eq_lintegral_ofReal (hg'.const_mul D)
      (ae_of_all _ fun y => mul_nonneg hD (sq_nonneg _)), integral_const_mul]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ hD
    refine (show (∫ y, g y) ≤ 2 * Real.pi / ((2 : ℝ) * c * N ^ 2) from
      by simpa only [g, Real.rpow_two] using hbound).trans_eq ?_
    dsimp only [C]
    ring
  have hSlice (s : ℝ) : (∫⁻ y : Torus2, ‖R (s, y)‖ₑ ^ (2 : ℕ)) ≤
      W.indicator (fun _ => ENNReal.ofReal (D * C)) s := by
    by_cases hs : s ∈ Ioc 0 t
    · by_cases hLag : N ^ 2 * (t - s) ∈ Icc (1 / 16 : ℝ) 16
      · have hUpper : t - s ≤ 16 / N ^ 2 :=
          (le_div_iff₀ (pow_pos hN 2)).mpr ((mul_comm _ _).trans_le hLag.2)
        have hsW : s ∈ W := ⟨by linarith, hs.2⟩
        rw [indicator_of_mem hsW]
        refine (lintegral_mono fun y => ?_).trans hKg
        have h := (norm_cutoffVariance_row_sub_le A B j (s := s) (t := t) y).trans
          (by simpa only [indicator_of_mem hs, indicator_of_mem hLag] using hAB s hs y)
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (mul_pow _ _ _)
      · have hz (y : Torus2) : R (s, y) = 0 := by
          apply norm_le_zero_iff.mp
          exact (norm_cutoffVariance_row_sub_le A B j (s := s) (t := t) y).trans
            (by simpa only [indicator_of_mem hs, indicator_of_notMem hLag, mul_zero]
              using hAB s hs y)
        simp [hz]
    · have hz (y : Torus2) : R (s, y) = 0 := norm_le_zero_iff.mp
        (by simpa only [indicator_of_notMem hs] using
          norm_cutoffVariance_row_sub_le A B j (s := s) (t := t) y)
      simp [hz]
  change (∫⁻ z : ℝ × Torus2, ‖R z‖ₑ ^ (2 : ℕ)) ≤ _
  rw [Measure.volume_eq_prod]
  refine (lintegral_prod_le _).trans ((lintegral_mono hSlice).trans ?_)
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (show 0 ≤ D * C by dsimp only [D, C]; positivity)]
  apply ENNReal.ofReal_le_ofReal
  dsimp only [W, D, C]
  field_simp [hN.ne', hc.ne']
  ring_nf
  exact le_rfl

omit [FiniteDimensional ℝ E] in
private theorem ofReal_norm_cutoffVariance_smul_sub (A B : E →L[ℝ] E) (a b : ℝ) :
    ENNReal.ofReal ‖a • A - (a * b) • B‖ =
      ENNReal.ofReal |a| * ENNReal.ofReal ‖A - b • B‖ := by
  have he : a • (A - b • B) = a • A - (a * b) • B := by
    rw [smul_sub, smul_smul]
  rw [← he, norm_smul, Real.norm_eq_abs, ENNReal.ofReal_mul (abs_nonneg _)]

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem cutoffVariance_localizedRay_smul
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) {φ ψ : (Fin 2 → ℝ) → ℝ}
    (hψ : ∀ᶠ z in 𝓝ˢ (tsupport φ), ψ z = 1) (k τ : ℝ) (y : Fin 2 → ℝ) (x : Torus2)
    (hk : φ (centredCellLift y x - y) = 0 → k = 0) :
    k • localizedRayTransportOperator act hSkew hB ψ y τ x =
      k • transportAlongRay act hSkew hB y τ (centredCellLift y x - y) 1 := by
  by_cases hd : centredCellLift y x - y ∈ tsupport φ
  · have hψd := ((eventually_nhdsSet_iff_forall.mp hψ) _ hd).self_of_nhds
    simp only [localizedRayTransportOperator, hψd, one_smul]
  · have hφd := Function.notMem_support.mp (fun h => hd (subset_tsupport _ h))
    rw [hk hφd, zero_smul, zero_smul]

/-- Internal (#106). For the two actual heat kernels, positive-source comparison
with flat heat transported on the same ray. The lag regulator appears as a common factor. -/
theorem eventually_cutoffVariance_sectorKernel_comparison (S : YMHSetting n 𝔤 V) :
    ∃ (φ : (Fin 2 → ℝ) → ℝ) (r : ℝ), 0 < r ∧ (∀ z, φ z ∈ Icc (0 : ℝ) 1) ∧
      (∀ z, ‖z‖ < r → φ z = 1) ∧ ∀ᶠ C₀ in atTop,
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {s t T α L : ℝ}
        (hs : 0 < s) (_hst : s < t) (_ht : t ≤ T), T ≤ 1 → α ∈ Icc (0 : ℝ) 1 → 1 ≤ L →
        ∀ {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B),
        let F := fun u => curvature S (B u)
        (ENNReal.ofReal (T ^ ((1 - α) / 2)) *
          curvNorm S B (fun u x i j => u ^ (-(1 - α) / 2) • F u x i j) 0 T 1) ^ 2 ≤
            ENNReal.ofReal L →
        ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
          IsCovHeatKernelCurv S S.bracket T B q → IsCovHeatKernel (higgsAct S) T B p →
          ∀ (a : ℝ) (y : Fin 2 → ℝ) (x : Torus2),
          let hBc := hB.1.continuousOn.mono (prod_mono
            (show Icc s T ⊆ Ioc 0 T from fun _ hu => ⟨hs.trans_le hu.1, hu.2⟩) Subset.rfl)
          let τ := t - s
          let d := centredCellLift y x - y
          let R := transportAlongRay S.bracket S.inner_bracket_left hBc y τ d 1
          let P := transportAlongRay (higgsAct S) S.inner_rhoStar_left hBc y τ d 1
          let k := torusHeatKernel τ (x - torusProj y) * φ d
          let A := ∫ u in s..t, ⨆ z : Torus2, ‖covDivCurvature S (B u) z‖
          let G := Real.sqrt (∫ u in s..t, (⨆ z : Torus2, ‖F u z 0 1‖) ^ 2)
          let H := L * (T⁻¹ * τ) ^ (1 - α) * s ^ (-α) * τ ^ α + (A + G) * Real.sqrt τ
          let D := ENNReal.ofReal (C * |a| * (Real.exp (-(c * dist x (torusProj y) ^ 2 / τ)) / τ))
          ENNReal.ofReal ‖a • q s (torusProj y) t x - (a * k) • oneFormHeatKernel R‖ ≤
              D * gronwallFactor C₀ F s t *
                (ENNReal.ofReal H * (1 + curvNorm S B F s t 0) + curvNorm S B F s t 1) ∧
            ENNReal.ofReal ‖a • p s (torusProj y) t x - (a * k) • P‖ ≤ D * ENNReal.ofReal H := by
  let b : ContDiffBump (0 : Fin 2 → ℝ) := ⟨1 / 20, 1 / 10, by norm_num, by norm_num⟩
  let b' : ContDiffBump (0 : Fin 2 → ℝ) := ⟨1 / 5, 1 / 4, by norm_num, by norm_num⟩
  have hb : tsupport (b : (Fin 2 → ℝ) → ℝ) ⊆ Metric.closedBall 0 (1 / 10) := by
    rw [b.tsupport_eq]
  have hNear (z : Fin 2 → ℝ) (hz : ‖z‖ < (1 : ℝ) / 20) : b z = 1 :=
    b.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hz.le)
  have hAbs (z : Fin 2 → ℝ) : |b z| ≤ 1 := (abs_of_nonneg (b.nonneg' z)).trans_le b.le_one
  have hb' : tsupport (b' : (Fin 2 → ℝ) → ℝ) ⊆ {z | ∀ i, |z i| ≤ (1 : ℝ) / 4} := by
    rw [b'.tsupport_eq]
    intro z hz i
    exact (norm_le_pi_norm z i).trans (mem_closedBall_zero_iff.mp hz)
  have hNest : ∀ᶠ z in 𝓝ˢ (tsupport (b : (Fin 2 → ℝ) → ℝ)), b' z = 1 := by
    rw [eventually_nhdsSet_iff_forall]
    intro z hz
    have hz' : z ∈ Metric.ball (0 : Fin 2 → ℝ) (1 / 5) := by
      have hz₀ := mem_closedBall_zero_iff.mp (hb hz)
      rw [Metric.mem_ball, dist_zero_right]
      exact hz₀.trans_lt (by norm_num)
    filter_upwards [Metric.isOpen_ball.mem_nhds hz'] with w hw
    exact b'.one_of_mem_closedBall (Metric.ball_subset_closedBall hw)
  have hπ : (1 / 4 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  obtain ⟨c, hc, hq⟩ := exists_eventually_norm_curvatureParametrix_terminalValue_le
    (by norm_num : 0 < (1 : ℝ) / 20) b.contDiff hb hNear hAbs S
  obtain ⟨C₁, hC₁, hp⟩ := exists_norm_covHeatKernel_sub_localizedRayParametrix_le_strongerCurvNorm
    (E := V) (by norm_num : 0 < (1 : ℝ) / 20) b.contDiff hb hNear hAbs S
  refine ⟨b, 1 / 20, by norm_num, fun z => ⟨b.nonneg' z, b.le_one⟩, hNear, ?_⟩
  filter_upwards [hq] with C₀ hq
  obtain ⟨C₂, hC₂, hq⟩ := hq
  let act := higgsAct S
  let C₃ := C₁ * (1 + ‖act.toContinuousBilinearMap‖) ^ 2
  let c' := min c (1 / 64)
  have hc' : 0 < c' := lt_min hc (by norm_num)
  refine ⟨C₂ + C₃, c', by dsimp [C₃]; positivity, hc', ?_⟩
  intro s t T α L hs hst ht hT hα hL B hB F hNorm q p hq' hp' a y x
    hBc τ d R P k A G H D
  obtain ⟨⟨p₀, hp₀⟩, _⟩ := exists_isCovHeatKernel_bracket_and_unique_on S hB
  have hk : b d = 0 → k = 0 := fun h => by simp only [k, h, mul_zero]
  have hLie (X Z : 𝔤) :
      act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Z) =
        (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Z) -
          (act.toContinuousBilinearMap Z).comp (act.toContinuousBilinearMap X) :=
    ContinuousLinearMap.ext (S.ρStar_act X Z)
  have hτ : 0 < τ := sub_pos.mpr hst
  have hGauss (c₁ c₂ : ℝ) (hc₁₂ : c₁ ≤ c₂) :
      Real.exp (-(c₂ * dist x (torusProj y) ^ 2 / τ)) / τ ≤
        Real.exp (-(c₁ * dist x (torusProj y) ^ 2 / τ)) / τ := by
    gcongr
  have hN : 0 ≤ H := by
    have hA : 0 ≤ A := intervalIntegral.integral_nonneg_of_forall hst.le
      fun _ => Real.iSup_nonneg fun _ => norm_nonneg _
    have hT₀ : 0 < T := hs.trans (hst.trans_le ht)
    dsimp only [H, G]
    positivity
  have hC₃ : 0 ≤ C₃ := by dsimp [C₃]; positivity
  have hCoeff {K c₀ : ℝ} (hK : 0 ≤ K) (hKC : K ≤ C₂ + C₃) (hcc : c' ≤ c₀) :
      ENNReal.ofReal |a| * ENNReal.ofReal K *
        ENNReal.ofReal (Real.exp (-(c₀ * dist x (torusProj y) ^ 2 / τ)) / τ) ≤ D := by
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) hK)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (|a| * (C₂ + C₃)) * (Real.exp (-(c' * dist x (torusProj y) ^ 2 / τ)) / τ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hKC (abs_nonneg _)) (hGauss c' c₀ hcc)
          (by positivity) (by positivity)
      _ = _ := by rw [mul_comm |a|]
  have hConnection := hq hs hst ht hT hα hL hB hNorm hp₀ hq' y b'.contDiff hπ hb' hNest x
  dsimp only at hConnection
  change ENNReal.ofReal ‖q s (torusProj y) t x -
    k • oneFormHeatKernel (localizedRayTransportOperator S.bracket S.inner_bracket_left
      hBc b' y τ x)‖ ≤ ENNReal.ofReal C₂ * gronwallFactor C₀ F s t *
        (ENNReal.ofReal H * (1 + curvNorm S B F s t 0) + curvNorm S B F s t 1) *
        ENNReal.ofReal (Real.exp (-(c * dist x (torusProj y) ^ 2 / τ)) / τ) at hConnection
  rw [← map_smul, cutoffVariance_localizedRay_smul _ _ _ hNest k τ y x hk,
    map_smul] at hConnection
  have hHiggs := hp act S.inner_rhoStar_left hLie hs hst ht hT hα hL hB hNorm hp' y
    b'.contDiff hπ hb' hNest x
  change ‖p s (torusProj y) t x - k • localizedRayTransportOperator (higgsAct S)
    S.inner_rhoStar_left hBc b' y τ x‖ ≤ C₃ * Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * τ)) *
      (H / τ) at hHiggs
  rw [cutoffVariance_localizedRay_smul (higgsAct S) S.inner_rhoStar_left hBc
    hNest k τ y x hk] at hHiggs
  have hExp : -‖x - torusProj y‖ ^ 2 / (64 * τ) =
      -((1 / 64 : ℝ) * dist x (torusProj y) ^ 2 / τ) := by
    rw [dist_eq_norm, div_mul_eq_div_div]
    ring
  rw [hExp] at hHiggs
  constructor
  · rw [ofReal_norm_cutoffVariance_smul_sub]
    refine (mul_le_mul' le_rfl hConnection).trans ?_
    calc
      _ = (ENNReal.ofReal |a| * ENNReal.ofReal C₂ *
          ENNReal.ofReal (Real.exp (-(c * dist x (torusProj y) ^ 2 / τ)) / τ)) *
          gronwallFactor C₀ F s t *
          (ENNReal.ofReal H * (1 + curvNorm S B F s t 0) + curvNorm S B F s t 1) := by ac_rfl
      _ ≤ _ := mul_le_mul' (mul_le_mul' (hCoeff hC₂.le (le_add_of_nonneg_right hC₃)
        (min_le_left ..)) le_rfl) le_rfl
  · rw [ofReal_norm_cutoffVariance_smul_sub]
    refine (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hHiggs)).trans ?_
    have he : C₃ * Real.exp (-((1 / 64 : ℝ) * dist x (torusProj y) ^ 2 / τ)) * (H / τ) =
        C₃ * (Real.exp (-((1 / 64 : ℝ) * dist x (torusProj y) ^ 2 / τ)) / τ) * H := by ring
    rw [he, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hC₃, ← mul_assoc]
    simpa only [mul_assoc] using
      mul_le_mul' (hCoeff hC₃ (le_add_of_nonneg_left hC₂.le) (min_le_right ..))
        (le_rfl (a := ENNReal.ofReal H))

/-- Internal (#106). When the positive source time is at least the lag, the
value parametrix numerator gains the normalized lag to power `(1 - α) / 2`. -/
theorem exists_cutoffVariance_lateSource_numerator_le (S : YMHSetting n 𝔤 V) :
    ∃ C > (0 : ℝ), ∀ {s t T α L : ℝ}, 0 < s → s < t → t ≤ T → t - s ≤ s →
      α ∈ Icc (0 : ℝ) 1 → 0 ≤ L → ∀ {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Ioc 0 T) B →
      let τ := t - s
      let β := (1 - α) / 2
      let F := fun u => curvature S (B u)
      let W := ENNReal.ofReal (T ^ β) *
        curvNorm S B (fun u x i j => u ^ (-β) • F u x i j) 0 T 1
      let A := ∫ u in s..t, ⨆ z : Torus2, ‖covDivCurvature S (B u) z‖
      let G := Real.sqrt (∫ u in s..t, (⨆ z : Torus2, ‖F u z 0 1‖) ^ 2)
      ENNReal.ofReal (L * (T⁻¹ * τ) ^ (1 - α) * s ^ (-α) * τ ^ α + (A + G) * Real.sqrt τ) ≤
        ENNReal.ofReal ((τ / T) ^ β) * (ENNReal.ofReal L + ENNReal.ofReal C * W) := by
  obtain ⟨D, hD, hTime⟩ := exists_timeConnection_L1_le_strongerCurvNorm_internal S
  refine ⟨D + 1, by positivity, ?_⟩
  intro s t T α L hs hst ht hτs hα hL B hB τ β F W A G
  let U := curvNorm S B (fun u x i j => u ^ (-β) • F u x i j) 0 T 1
  have hτ : 0 < τ := sub_pos.mpr hst
  have hT : 0 < T := hs.trans (hst.trans_le ht)
  have hτT : τ ≤ T := (sub_le_self t hs.le).trans ht
  have hβ : 0 ≤ β := by dsimp only [β]; linarith [hα.2]
  have hx : 0 ≤ τ / T := div_nonneg hτ.le hT.le
  have hx₁ : τ / T ≤ 1 := div_le_one_of_le₀ hτT hT.le
  have hA₀ : 0 ≤ A := intervalIntegral.integral_nonneg_of_forall hst.le
    fun _ => Real.iSup_nonneg fun _ => norm_nonneg _
  have hA : ENNReal.ofReal A ≤ ENNReal.ofReal (D * s ^ (-α / 2)) * U := by
    refine ((ofReal_intervalIntegral_le_lintegral
      (φ := fun u => ⨆ z : Torus2, ‖covDivCurvature S (B u) z‖)
      hst.le (fun u _ => Real.iSup_nonneg fun _ => norm_nonneg _)).trans
        (lintegral_mono fun _ => ofReal_iSup_le_iSup_ofReal _)).trans ?_
    simpa only [U, F, β, neg_div] using hTime hs hst.le ht hα hB
  have hG₀ : 0 ≤ G := Real.sqrt_nonneg _
  have hG : ENNReal.ofReal G ≤ ENNReal.ofReal (s ^ (-α / 2)) * U := by
    let f (u : ℝ) := ⨆ z : Torus2, ‖F u z 0 1‖
    have hi : 0 ≤ ∫ u in s..t, f u ^ 2 := intervalIntegral.integral_nonneg_of_forall hst.le
      fun _ => sq_nonneg _
    change ENNReal.ofReal (Real.sqrt (∫ u in s..t, f u ^ 2)) ≤ _
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hi (by norm_num)]
    have hi' : ENNReal.ofReal (∫ u in s..t, f u ^ 2) ≤
        ∫⁻ u in Icc s t, (⨆ z : Torus2, ENNReal.ofReal (twoFormNorm (F u z))) ^ (2 : ℝ) := by
      refine (ofReal_intervalIntegral_le_lintegral hst.le
        (φ := fun u => f u ^ 2) fun _ _ => sq_nonneg _).trans (lintegral_mono fun u => ?_)
      rw [ENNReal.ofReal_pow (Real.iSup_nonneg fun _ => norm_nonneg _), ENNReal.rpow_two]
      exact pow_le_pow_left' (ofReal_iSup_norm_curvature01_le_iSup_twoFormNorm S (B u)) 2
    have hRaw := curvature_L2_le_strongerCurvNorm_internal S hs hst.le ht hα B
    exact (ENNReal.rpow_le_rpow hi' (by norm_num)).trans (by
      simpa only [U, F, β, neg_div] using hRaw)
  have hP : s ^ (-α) * τ ^ α ≤ 1 := by
    calc
      _ ≤ τ ^ (-α) * τ ^ α := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hτ hτs (by linarith [hα.1])) (Real.rpow_nonneg hτ.le _)
      _ = 1 := by rw [← Real.rpow_add hτ, neg_add_cancel, Real.rpow_zero]
  have hQ : (T⁻¹ * τ) ^ (1 - α) * s ^ (-α) * τ ^ α ≤ (τ / T) ^ β := by
    rw [mul_assoc, inv_mul_eq_div]
    calc
      _ ≤ (τ / T) ^ (1 - α) := mul_le_of_le_one_right (Real.rpow_nonneg hx _) hP
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (div_pos hτ hT) hx₁
        (by dsimp only [β]; linarith [hα.2])
  have hR : s ^ (-α / 2) * Real.sqrt τ ≤ τ ^ β := calc
    _ ≤ τ ^ (-α / 2) * Real.sqrt τ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hτ hτs (by linarith [hα.1])) (Real.sqrt_nonneg τ)
    _ = _ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hτ]
      congr 1
      dsimp only [β]
      ring
  have hRw : τ ^ β = (τ / T) ^ β * T ^ β := by
    rw [← Real.mul_rpow hx hT.le, div_mul_cancel₀ _ hT.ne']
  have hSum : ENNReal.ofReal (A + G) ≤
      ENNReal.ofReal (D + 1) * ENNReal.ofReal (s ^ (-α / 2)) * U := by
    rw [ENNReal.ofReal_add hA₀ hG₀, ENNReal.ofReal_add hD.le zero_le_one,
      ENNReal.ofReal_one, add_mul, add_mul, one_mul, ← ENNReal.ofReal_mul hD.le]
    exact add_le_add hA hG
  have hAG : ENNReal.ofReal ((A + G) * Real.sqrt τ) ≤
      ENNReal.ofReal ((τ / T) ^ β) * (ENNReal.ofReal (D + 1) * W) := by
    rw [ENNReal.ofReal_mul (add_nonneg hA₀ hG₀)]
    refine (mul_le_mul' hSum le_rfl).trans ?_
    calc
      _ = ENNReal.ofReal (D + 1) * ENNReal.ofReal (s ^ (-α / 2) * Real.sqrt τ) * U := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _)]
        ac_rfl
      _ ≤ ENNReal.ofReal (D + 1) * ENNReal.ofReal (τ ^ β) * U :=
        mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hR)) le_rfl
      _ = _ := by rw [hRw, ENNReal.ofReal_mul (Real.rpow_nonneg hx _)]; dsimp only [W, U]; ac_rfl
  rw [ENNReal.ofReal_add (by positivity) (by positivity), mul_add]
  apply add_le_add _ hAG
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hx _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = L * ((T⁻¹ * τ) ^ (1 - α) * s ^ (-α) * τ ^ α) := by ring
    _ ≤ L * (τ / T) ^ β := mul_le_mul_of_nonneg_left hQ hL
    _ = _ := mul_comm ..

section Loss

private noncomputable def varianceWeightedCurvature (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T α : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (T ^ ((1 - α) / 2)) *
    curvNorm S B (fun u x i j => u ^ (-(1 - α) / 2) • curvature S (B u) x i j) 0 T 1

private noncomputable def varianceCurvatureBudget (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T α : ℝ) : ℝ≥0∞ :=
  1 + curvNorm S B (fun u => curvature S (B u)) 0 T 100 + varianceWeightedCurvature S B T α

private theorem one_le_varianceCurvatureBudget (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T α : ℝ) :
    1 ≤ varianceCurvatureBudget S B T α := by
  unfold varianceCurvatureBudget
  exact le_self_add.trans le_self_add

private theorem varianceWeightedCurvature_le_budget (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T α : ℝ) :
    varianceWeightedCurvature S B T α ≤ varianceCurvatureBudget S B T α := by
  unfold varianceCurvatureBudget
  exact le_add_self

private theorem lossFactor_eq_varianceCurvatureBudget (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (C₀ ϰ T : ℝ) :
    lossFactor S C₀ ϰ T B = gronwallFactor C₀ (fun u => curvature S (B u)) 0 T *
      varianceCurvatureBudget S B T (roughDataWeightOf ϰ) ^ (100 : ℕ) := rfl

private theorem varianceGronwall_mul_budget_le_loss (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {C₀ ϰ T s t : ℝ}
    (hC₀ : 0 ≤ C₀) (hs : 0 ≤ s) (ht : t ≤ T) {j : ℕ} (hj : j ≤ 100) :
    gronwallFactor C₀ (fun u => curvature S (B u)) s t *
      varianceCurvatureBudget S B T (roughDataWeightOf ϰ) ^ j ≤ lossFactor S C₀ ϰ T B := by
  rw [lossFactor_eq_varianceCurvatureBudget]
  exact mul_le_mul' (gronwallFactor_mono_interval hC₀ _ hs ht)
    (pow_le_pow_right₀ (one_le_varianceCurvatureBudget S B T _) hj)

private theorem varianceCurvatureBudget_le_loss (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {C₀ ϰ T : ℝ} (hC₀ : 0 ≤ C₀) :
    varianceCurvatureBudget S B T (roughDataWeightOf ϰ) ≤ lossFactor S C₀ ϰ T B := by
  have hg : 1 ≤ gronwallFactor C₀ (fun u => curvature S (B u)) 0 T :=
    one_le_gronwallFactor hC₀ _ _ _
  have h := varianceGronwall_mul_budget_le_loss S (B := B) (ϰ := ϰ)
    hC₀ (s := 0) (t := T) le_rfl le_rfl (j := 1) (by decide)
  rw [pow_one] at h
  exact (le_mul_of_one_le_left' hg).trans h

variable {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω]

/-- Internal (#106). The horizon-scaled weighted curvature term is bounded by
the admissible power loss. -/
theorem cutoffVariance_weighted_curvature_le_loss (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (hI : I.Admissible C₀ ϰ T₀) :
    ENNReal.ofReal (I.T ^ ((1 - roughDataWeightOf ϰ) / 2)) *
      curvNorm S I.B (fun u x i j => u ^ (-(1 - roughDataWeightOf ϰ) / 2) •
        curvature S (I.B u) x i j) 0 I.T 1 ≤ ENNReal.ofReal (I.T ^ (-deltaLossOf ϰ)) := by
  change varianceWeightedCurvature S I.B I.T (roughDataWeightOf ϰ) ≤ _
  exact (varianceWeightedCurvature_le_budget S I.B I.T _).trans
    ((varianceCurvatureBudget_le_loss S I.B hC₀).trans hI.2.2.2.2.2.1)

/-- Internal (#106). The local Gronwall factor is bounded by the admissible
power loss even after removing the curvature polynomial. -/
theorem cutoffVariance_gronwall_le_loss (I : Inputs S χ Ω) {C₀ ϰ T₀ s t : ℝ}
    (hC₀ : 0 ≤ C₀) (hI : I.Admissible C₀ ϰ T₀) (hs : 0 ≤ s) (ht : t ≤ I.T) :
    gronwallFactor C₀ (fun u => curvature S (I.B u)) s t ≤
      ENNReal.ofReal (I.T ^ (-deltaLossOf ϰ)) := by
  have h := varianceGronwall_mul_budget_le_loss S (B := I.B) (ϰ := ϰ) hC₀ hs ht
    (j := 0) (by decide)
  rw [pow_zero, mul_one] at h
  exact h.trans hI.2.2.2.2.2.1

private theorem varianceLocalCurvature_le_budget (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {s t T α : ℝ} (hs : 0 ≤ s) (ht : t ≤ T) :
    1 + curvNorm S B (fun u => curvature S (B u)) s t 0 ≤ varianceCurvatureBudget S B T α := by
  let F := fun u => curvature S (B u)
  have h : curvNorm S B F s t 0 ≤ curvNorm S B F 0 T 100 :=
    (curvNorm_mono_interval S B F hs ht 0).trans (curvNorm_mono_k S B F 0 T (by decide))
  change 1 + curvNorm S B F s t 0 ≤ 1 + curvNorm S B F 0 T 100 + _
  exact (add_le_add le_rfl h).trans le_self_add

private theorem variance_curvatureParameter (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {C₀ ϰ T : ℝ} (hC₀ : 0 ≤ C₀)
    (hLoss : lossFactor S C₀ ϰ T B < ⊤) :
    ∃ L : ℝ, 1 ≤ L ∧ varianceWeightedCurvature S B T (roughDataWeightOf ϰ) ^ (2 : ℕ) ≤
      ENNReal.ofReal L ∧ ENNReal.ofReal L =
        varianceCurvatureBudget S B T (roughDataWeightOf ϰ) ^ (2 : ℕ) := by
  let X := varianceCurvatureBudget S B T (roughDataWeightOf ϰ)
  have hX : X ≠ ⊤ := ((varianceCurvatureBudget_le_loss S B hC₀).trans_lt hLoss).ne
  have h1 : 1 ≤ X := one_le_varianceCurvatureBudget S B T _
  have hL : 1 ≤ X.toReal ^ (2 : ℕ) := one_le_pow₀ (by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hX h1)
  have hEq : ENNReal.ofReal (X.toReal ^ (2 : ℕ)) = X ^ (2 : ℕ) := by
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hX]
  exact ⟨_, hL, hEq.symm ▸ pow_le_pow_left' (varianceWeightedCurvature_le_budget S B T _) 2, hEq⟩

private theorem variance_late_polynomial_le {X V W N A H c₁ c₂ : ℝ≥0∞}
    (hX : 1 ≤ X) (hW : W ≤ X) (hN : N ≤ V * (X ^ (2 : ℕ) + c₁ * W))
    (hA : A ≤ X) (hH : H ≤ V * (c₂ * W)) :
    N * A + H ≤ V * ((1 + c₁ + c₂) * X ^ (3 : ℕ)) := by
  have hX2 : X ≤ X ^ (2 : ℕ) := by
    simpa only [pow_one] using pow_le_pow_right₀ hX (show (1 : ℕ) ≤ 2 by decide)
  have hX3 : X ≤ X ^ (3 : ℕ) := by
    simpa only [pow_one] using pow_le_pow_right₀ hX (show (1 : ℕ) ≤ 3 by decide)
  have hN' : N ≤ V * ((1 + c₁) * X ^ (2 : ℕ)) := by
    refine hN.trans (mul_le_mul' le_rfl ?_)
    rw [add_mul, one_mul]
    exact add_le_add le_rfl (mul_le_mul' le_rfl (hW.trans hX2))
  have hFirst : N * A ≤ V * ((1 + c₁) * X ^ (3 : ℕ)) := by
    refine (mul_le_mul' hN' hA).trans_eq ?_
    calc
      _ = V * ((1 + c₁) * (X ^ (2 : ℕ) * X)) := by ac_rfl
      _ = _ := by rw [← pow_succ]
  have hSecond : H ≤ V * (c₂ * X ^ (3 : ℕ)) :=
    hH.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hW.trans hX3)))
  exact (add_le_add hFirst hSecond).trans_eq (by rw [← mul_add, ← add_mul])

private theorem variance_localWeightedCurvature_le (S : YMHSetting n 𝔤 V) :
    ∃ C > (0 : ℝ), ∀ {s t T α : ℝ}, 0 ≤ s → s < t → t ≤ T → 0 < T →
      α ∈ Icc (0 : ℝ) 1 → ∀ {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Ioc 0 T) B →
      curvNorm S B (fun u => curvature S (B u)) s t 1 ≤
        ENNReal.ofReal (((t - s) / T) ^ ((1 - α) / 2)) *
          (ENNReal.ofReal C * varianceWeightedCurvature S B T α) := by
  obtain ⟨C, hC, hSub⟩ := exists_curvNorm_subslab_le_strongerCurvNorm_internal S
  refine ⟨C, hC, ?_⟩
  intro s t T α hs hst ht hT hα B hB
  let β : ℝ := (1 - α) / 2
  let τ : ℝ := t - s
  have hτ : 0 < τ := sub_pos.mpr hst
  have hdiv : 0 ≤ τ / T := div_nonneg hτ.le hT.le
  have hτβ : τ ^ β = (τ / T) ^ β * T ^ β := by
    rw [← Real.mul_rpow hdiv hT.le, div_mul_cancel₀ _ hT.ne']
  have h := hSub hs hst ht hα hB
  change curvNorm S B (fun u => curvature S (B u)) s t 1 ≤
    ENNReal.ofReal (C * τ ^ β) * _ at h
  refine h.trans_eq ?_
  rw [hτβ, ENNReal.ofReal_mul hC.le, ENNReal.ofReal_mul (Real.rpow_nonneg hdiv β)]
  unfold varianceWeightedCurvature
  ac_rfl

private noncomputable def varianceValueNumerator (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T α L s t : ℝ) : ℝ :=
  let A := ∫ u in s..t, ⨆ z : Torus2, ‖covDivCurvature S (B u) z‖
  let G := Real.sqrt (∫ u in s..t, (⨆ z : Torus2, ‖curvature S (B u) z 0 1‖) ^ 2)
  L * (T⁻¹ * (t - s)) ^ (1 - α) * s ^ (-α) * (t - s) ^ α + (A + G) * Real.sqrt (t - s)

private theorem variance_lateProduct_le {g X v h Q M : ℝ≥0∞}
    (hh : h ≤ v * (Q * X ^ (3 : ℕ))) (hG : g * X ^ (3 : ℕ) ≤ M) :
    g * h ≤ Q * M * v := by
  calc
    _ ≤ g * (v * (Q * X ^ (3 : ℕ))) := mul_le_mul' le_rfl hh
    _ = Q * (g * X ^ (3 : ℕ)) * v := by ac_rfl
    _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl hG) le_rfl

private theorem variance_lateFactors_le (S : YMHSetting n 𝔤 V) :
    ∃ C > (0 : ℝ), ∀ {B : ℝ → Torus2 → OneFormVal 𝔤} {T ϰ C₀ s t : ℝ},
      0 ≤ C₀ → IsYMFlowOn S (Ioc 0 T) B →
      lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
      roughDataWeightOf ϰ ∈ Icc (0 : ℝ) (1 / 2) → 0 < s → s < t → t ≤ T → t - s ≤ s →
      ∃ L : ℝ, 1 ≤ L ∧ varianceWeightedCurvature S B T (roughDataWeightOf ϰ) ^ (2 : ℕ) ≤
        ENNReal.ofReal L ∧
        let F := fun u => curvature S (B u)
        let H := ENNReal.ofReal (varianceValueNumerator S B T (roughDataWeightOf ϰ) L s t)
        gronwallFactor C₀ F s t * (H * (1 + curvNorm S B F s t 0) + curvNorm S B F s t 1) ≤
          ENNReal.ofReal (C * T ^ (-deltaLossOf ϰ) * (((t - s) / T) ^ (1 / 4 : ℝ))) := by
  obtain ⟨C₁, hC₁, hNum⟩ := exists_cutoffVariance_lateSource_numerator_le S
  obtain ⟨C₂, hC₂, hSub⟩ := variance_localWeightedCurvature_le S
  let C : ℝ := 1 + C₁ + C₂
  have hC : 0 < C := add_pos (add_pos zero_lt_one hC₁) hC₂
  refine ⟨C, hC, ?_⟩
  intro B T ϰ C₀ s t hC₀ hB hLoss hα hs hst ht hLag
  let α : ℝ := roughDataWeightOf ϰ
  let F := fun u => curvature S (B u)
  let W := varianceWeightedCurvature S B T α
  let X := varianceCurvatureBudget S B T α
  let v := ENNReal.ofReal (((t - s) / T) ^ ((1 - α) / 2))
  let G := T ^ (-deltaLossOf ϰ)
  have hT : 0 < T := hs.trans (hst.trans_le ht)
  have ha : α ∈ Icc (0 : ℝ) 1 := ⟨hα.1, hα.2.trans (by norm_num)⟩
  obtain ⟨L, hL, hW, hLx⟩ := variance_curvatureParameter S B hC₀
    (hLoss.trans_lt ENNReal.ofReal_lt_top)
  let H := ENNReal.ofReal (varianceValueNumerator S B T α L s t)
  have hN : H ≤ v * (ENNReal.ofReal L + ENNReal.ofReal C₁ * W) := by
    simpa only [H, varianceValueNumerator, v, W, varianceWeightedCurvature, neg_div] using
      hNum (s := s) (t := t) (T := T) (α := α) (L := L)
        hs hst ht hLag ha (zero_le_one.trans hL) (B := B) hB
  have hL' : ENNReal.ofReal L = X ^ (2 : ℕ) := hLx
  rw [hL'] at hN
  have hLocal : 1 + curvNorm S B F s t 0 ≤ X :=
    varianceLocalCurvature_le_budget S B (α := α) hs.le ht
  have hWeighted : curvNorm S B F s t 1 ≤ v * (ENNReal.ofReal C₂ * W) :=
    hSub (α := α) hs.le hst ht hT ha (B := B) hB
  have hPoly : H * (1 + curvNorm S B F s t 0) + curvNorm S B F s t 1 ≤
      v * ((1 + ENNReal.ofReal C₁ + ENNReal.ofReal C₂) * X ^ (3 : ℕ)) :=
    variance_late_polynomial_le (X := X) (V := v) (W := W) (N := H)
      (one_le_varianceCurvatureBudget S B T α)
      (varianceWeightedCurvature_le_budget S B T α) hN hLocal hWeighted
  have hGr : gronwallFactor C₀ F s t * X ^ (3 : ℕ) ≤ ENNReal.ofReal G :=
    (varianceGronwall_mul_budget_le_loss S (B := B) (ϰ := ϰ) hC₀ hs.le ht
      (by decide : (3 : ℕ) ≤ 100)).trans hLoss
  have hCeq : (1 : ℝ≥0∞) + ENNReal.ofReal C₁ + ENNReal.ofReal C₂ = ENNReal.ofReal C := by
    rw [show C = 1 + C₁ + C₂ from rfl, ENNReal.ofReal_add (add_nonneg zero_le_one hC₁.le) hC₂.le,
      ENNReal.ofReal_add zero_le_one hC₁.le, ENNReal.ofReal_one]
  have hLagT : t - s ≤ T := (sub_le_self _ hs.le).trans ht
  have hβ : (1 / 4 : ℝ) ≤ (1 - α) / 2 := by
    have hα' : α ≤ 1 / 2 := hα.2
    linarith only [hα']
  have hv : v ≤ ENNReal.ofReal (((t - s) / T) ^ (1 / 4 : ℝ)) := ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_exponent_ge (div_pos (sub_pos.mpr hst) hT) ((div_le_one₀ hT).mpr hLagT)
      hβ)
  refine ⟨L, hL, hW, ?_⟩
  refine (variance_lateProduct_le hPoly hGr).trans ?_
  rw [hCeq, ← ENNReal.ofReal_mul hC.le]
  rw [ENNReal.ofReal_mul (mul_nonneg hC.le (Real.rpow_nonneg hT.le _))]
  exact mul_le_mul' le_rfl hv

end Loss

section KernelComparison

local notation "Y" => NoiseSpace 𝔤 V
local notation "Conn" => OneFormVal 𝔤

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem variance_yEndSum_norm_le (a : Conn →L[ℝ] Conn) (b : V →L[ℝ] V)
    {M : ℝ} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) : ‖yEndSum a b‖ ≤ M := by
  have hM := (norm_nonneg a).trans ha
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro z
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg z))).mp
  change ‖WithLp.toLp 2 (a z.fst, b z.snd)‖ ^ 2 ≤ (M * ‖z‖) ^ 2
  rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2 z,
    mul_add, ← mul_pow, ← mul_pow]
  exact add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) ((a.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ha (norm_nonneg _))) 2)
    (pow_le_pow_left₀ (norm_nonneg _) ((b.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) 2)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem variance_yEndSum_sub_smul (a a' : Conn →L[ℝ] Conn) (b b' : V →L[ℝ] V)
    (r : ℝ) :
    yEndSum a b - r • yEndSum a' b' = yEndSum (a - r • a') (b - r • b') := by
  ext z
  rfl

private theorem variance_comp_adjoint_eq_id (R : E →L[ℝ] E)
    (hR : ∀ u : E, ‖R u‖ = ‖u‖) : R.comp R.adjoint = ContinuousLinearMap.id ℝ E := by
  let L : E →ₗᵢ[ℝ] E := { R.toLinearMap with norm_map' := hR }
  have honto : Function.Surjective R := LinearMap.injective_iff_surjective.mp L.injective
  have hLeft : R.adjoint ∘L R = ContinuousLinearMap.id ℝ E :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self R).mp hR
  apply ContinuousLinearMap.ext
  intro z
  obtain ⟨u, rfl⟩ := honto z
  change R ((R.adjoint ∘L R) u) = R u
  rw [hLeft, ContinuousLinearMap.id_apply]

omit [FiniteDimensional ℝ V] in
private theorem variance_jointRay_norm_map
    (R : 𝔤 →L[ℝ] 𝔤) (P : V →L[ℝ] V) (hR : ∀ u, ‖R u‖ = ‖u‖)
    (hP : ∀ u, ‖P u‖ = ‖u‖) (z : Y) :
    ‖yEndSum (oneFormHeatKernel R) P z‖ = ‖z‖ := by
  have hC (w : Conn) : ‖oneFormHeatKernel R w‖ = ‖w‖ := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    congr 2 with i
    exact congrArg (fun a : ℝ => a ^ (2 : ℕ)) (hR (w i))
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖WithLp.toLp 2 (oneFormHeatKernel R z.fst, P z.snd)‖ ^ 2 = ‖z‖ ^ 2
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 z]
  change ‖oneFormHeatKernel R z.fst‖ ^ 2 + ‖P z.snd‖ ^ 2 = ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2
  rw [hC, hP]

private theorem variance_abs_gram_early (K : E →L[ℝ] E) {G p : ℝ} (hG : 1 ≤ G)
    (hp : 0 ≤ p) (hK : ‖K‖ ≤ G * p) (u v : E) :
    |inner ℝ (K.adjoint u) (K.adjoint v) - p ^ 2 * inner ℝ u v| ≤
      (2 * G ^ 2 * p ^ 2) * (‖u‖ * ‖v‖) := by
  have hA (z : E) : ‖K.adjoint z‖ ≤ (G * p) * ‖z‖ := by
    refine (K.adjoint.le_opNorm z).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_mul_of_nonneg_right hK (norm_nonneg z)
  have ha : |inner ℝ (K.adjoint u) (K.adjoint v)| ≤
      G ^ 2 * p ^ 2 * (‖u‖ * ‖v‖) := by
    refine ((abs_real_inner_le_norm _ _).trans (mul_le_mul (hA u) (hA v) (norm_nonneg _)
      (mul_nonneg (mul_nonneg (zero_le_one.trans hG) hp) (norm_nonneg _)))).trans_eq ?_
    ring
  have hb : |p ^ 2 * inner ℝ u v| ≤ G ^ 2 * p ^ 2 * (‖u‖ * ‖v‖) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg p)]
    refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (sq_nonneg p)).trans ?_
    rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg (sq_nonneg p) (mul_nonneg (norm_nonneg u)
      (norm_nonneg v))) (one_le_pow₀ hG)
  exact ((abs_sub _ _).trans (add_le_add ha hb)).trans_eq (by ring)

private theorem variance_abs_gram_late (K R : E →L[ℝ] E) {G p k D C : ℝ}
    (hG : 1 ≤ G) (hk : 0 ≤ k) (hkp : k ≤ p)
    (hK : ‖K‖ ≤ G * p) (hR : ∀ u : E, ‖R u‖ = ‖u‖)
    (hErr : ‖K - k • R‖ ≤ C * G * D) (hSpatial : p ^ 2 - k ^ 2 ≤ C * p * D)
    (u v : E) :
    |inner ℝ (K.adjoint u) (K.adjoint v) - p ^ 2 * inner ℝ u v| ≤
      (3 * C * G ^ 2 * p * D) * (‖u‖ * ‖v‖) := by
  have hp : 0 ≤ p := hk.trans hkp
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hRnorm : ‖R‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun z => (hR z).trans_le (one_mul _).ge)
  have hkr : ‖k • R‖ ≤ G * p := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk]
    calc
      _ ≤ k * 1 := mul_le_mul_of_nonneg_left hRnorm hk
      _ ≤ p := (mul_one k).le.trans hkp
      _ ≤ _ := le_mul_of_one_le_left hp hG
  have hTerm : 0 ≤ ‖K - k • R‖ := norm_nonneg _
  have hErr₀ : 0 ≤ C * G * D := hTerm.trans hErr
  have hLocal := abs_cutoffVariance_tested_row_sub_le K K R k k
    (variance_comp_adjoint_eq_id R hR) u v
  rw [← sq] at hLocal
  have hLocal' : |inner ℝ (K.adjoint u) (K.adjoint v) - k ^ 2 * inner ℝ u v| ≤
      (2 * C * G ^ 2 * p * D) * (‖u‖ * ‖v‖) := by
    refine hLocal.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    refine (add_le_add (mul_le_mul hErr hK (norm_nonneg _) hErr₀)
      (mul_le_mul hkr hErr hTerm (mul_nonneg hG₀ hp))).trans_eq ?_
    ring
  have hSq : 0 ≤ p ^ 2 - k ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hk hkp 2)
  have hFlat : |(p ^ 2 - k ^ 2) * inner ℝ u v| ≤ (C * G ^ 2 * p * D) * (‖u‖ * ‖v‖) := by
    have hz : 0 ≤ C * p * D := hSq.trans hSpatial
    rw [abs_mul, abs_of_nonneg hSq]
    refine (mul_le_mul hSpatial (abs_real_inner_le_norm _ _) (abs_nonneg _) hz).trans ?_
    have h' : C * p * D ≤ (G ^ 2) * (C * p * D) := le_mul_of_one_le_left hz (one_le_pow₀ hG)
    exact mul_le_mul_of_nonneg_right (h'.trans_eq (by ring)) (mul_nonneg (norm_nonneg _)
      (norm_nonneg _))
  rw [show inner ℝ (K.adjoint u) (K.adjoint v) - p ^ 2 * inner ℝ u v =
    (inner ℝ (K.adjoint u) (K.adjoint v) - k ^ 2 * inner ℝ u v) -
      (p ^ 2 - k ^ 2) * inner ℝ u v by ring]
  exact ((abs_sub _ _).trans (add_le_add hLocal' hFlat)).trans_eq (by ring)

private theorem variance_flat_heat_le_div {A d z : ℝ} (hA : 0 ≤ A) (hd : 0 < d)
    (hz : z ≤ 0) : A * Real.exp z / d ≤ A / d :=
  div_le_div_of_nonneg_right (mul_le_of_le_one_right hA (Real.exp_le_one_iff.mpr hz)) hd.le

private theorem variance_flat_cutoff_error_le {A r T d φ : ℝ} (z : Torus2)
    (hA : 0 ≤ A) (hr : 0 < r) (hd : 0 < d) (hdT : d ≤ T) (hT : T ≤ 1)
    (hNear : ‖z‖ < r → φ = 1)
    (hHeat : torusHeatKernel d z ≤ A * Real.exp (-‖z‖ ^ 2 / (8 * d)) / d) :
    torusHeatKernel d z ^ 2 - (torusHeatKernel d z * φ) ^ 2 ≤
      (8 * A / r ^ 2) * torusHeatKernel d z * ((d / T) ^ (1 / 4 : ℝ) / d) := by
  have hp : 0 ≤ torusHeatKernel d z := (torusHeatKernel_pos hd _).le
  have hT₀ : 0 < T := hd.trans_le hdT
  have hdiv : 0 < d / T := div_pos hd hT₀
  have hd1 : 0 ≤ (8 * A / r ^ 2) * torusHeatKernel d z := by
    exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hA) (sq_nonneg _)) hp
  have hOne : 1 ≤ (d / T) ^ (1 / 4 : ℝ) / d := by
    apply (le_div_iff₀ hd).mpr
    rw [one_mul]
    calc
      d ≤ d / T := (le_div_iff₀ hT₀).mpr (mul_le_of_le_one_right hd.le hT)
      _ ≤ _ := by
        nth_rw 1 [← Real.rpow_one (d / T)]
        exact Real.rpow_le_rpow_of_exponent_ge hdiv ((div_le_one₀ hT₀).mpr hdT) (by norm_num)
  by_cases h : ‖z‖ < r
  · rw [hNear h, mul_one, sub_self]
    exact mul_nonneg hd1 (zero_le_one.trans hOne)
  · have hOff : r ≤ ‖z‖ := le_of_not_gt h
    have hU : 0 < r ^ 2 / (8 * d) := div_pos (sq_pos_of_pos hr) (by positivity)
    have hExp : Real.exp (-‖z‖ ^ 2 / (8 * d)) ≤ (8 * d) / r ^ 2 := by
      have hExp₀ : Real.exp (-(r ^ 2 / (8 * d))) ≤ (r ^ 2 / (8 * d))⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ hU (by linarith [Real.add_one_le_exp (r ^ 2 / (8 * d))])
      refine (Real.exp_le_exp.mpr ?_).trans (hExp₀.trans_eq (inv_div _ _))
      rw [neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hr.le hOff 2) (by positivity)
    have hSmall : torusHeatKernel d z ≤ 8 * A / r ^ 2 := by
      refine (hHeat.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hExp hA) hd.le)).trans_eq ?_
      field_simp
    calc
      _ ≤ torusHeatKernel d z ^ 2 := sub_le_self _ (sq_nonneg _)
      _ ≤ (8 * A / r ^ 2) * torusHeatKernel d z := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hSmall hp
      _ ≤ _ := le_mul_of_one_le_right hd1 hOne

variable {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω]

private theorem variance_bracket_threshold_nonneg (S : YMHSetting n 𝔤 V) :
    0 ≤ 2 * ‖S.bracket.toContinuousBilinearMap‖ :=
  mul_nonneg zero_le_two (ContinuousLinearMap.opNorm_nonneg S.bracket.toContinuousBilinearMap)

private theorem variance_bareKernel_le (I : Inputs S χ Ω) {C₀ ϰ T₀ s t : ℝ}
    (hC₀ : 2 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀)
    (hI : I.Admissible C₀ ϰ T₀) (hs : 0 < s) (hst : s < t) (ht : t ≤ I.T) (x y : Torus2) :
    ‖yKernel I.q I.p s y t x‖ ≤ I.T ^ (-deltaLossOf ϰ) * torusHeatKernel (t - s) (x - y) := by
  let P := torusHeatKernel (t - s) (x - y)
  let G := I.T ^ (-deltaLossOf ϰ)
  let F := fun u => curvature S (I.B u)
  have hp : 0 ≤ P := (torusHeatKernel_pos (sub_pos.mpr hst) _).le
  have hB : IsYMFlowOn S (Ioc 0 I.T) I.B := hI.2.2.2.2.1.1.2.1
  have hC := variance_bracket_threshold_nonneg S
  have hE : ENNReal.ofReal (Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
        (∫ r in s..t, ⨆ z : Torus2, ‖F r z 0 1‖))) ≤ ENNReal.ofReal G :=
    ((ofReal_exp_curvature01_le_gronwallFactor S I.B hC hst.le).trans
      (gronwallFactor_mono_const hC₀ F s t)).trans
        (cutoffVariance_gronwall_le_loss I (hC.trans hC₀) hI hs.le ht)
  have hEx := (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hI.2.2.1.1.le _)).mp hE
  have hG : 1 ≤ G := ENNReal.one_le_ofReal.mp
    ((one_le_gronwallFactor (hC.trans hC₀) F s t).trans
      (cutoffVariance_gronwall_le_loss I (hC.trans hC₀) hI hs.le ht))
  change ‖yEndSum (I.q s y t x) (I.p s y t x)‖ ≤ G * P
  apply variance_yEndSum_norm_le
  · exact (norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel S hB hI.2.2.2.2.2.2.1
        hs hst ht y x).trans (mul_le_mul_of_nonneg_right hEx hp)
  · have hP := norm_isCovHeatKernel_le_torusHeatKernel_of_skew (higgsAct S) S.inner_rhoStar_left
      hI.2.2.2.2.2.2.2.2 hs hst ht
      (fun r hr => (contDiff_torusLift_slice hB.1 ⟨hs.trans hr.1, hr.2.le.trans ht⟩).of_le
        (by simp)) y x
    exact hP.trans (le_mul_of_one_le_left hp hG)

private theorem variance_kernel_error_of_factors {a K B G v τ : ℝ} {d g H : ℝ≥0∞}
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hG : 0 ≤ G) (hv : 0 ≤ v) (hτ : 0 < τ)
    (h : ENNReal.ofReal a ≤ d * g * H) (hd : d ≤ ENNReal.ofReal (K / τ))
    (hH : g * H ≤ ENNReal.ofReal (B * G * v)) : a ≤ (K * B) * G * (v / τ) := by
  have hD : 0 ≤ K / τ := div_nonneg hK hτ.le
  have hR := mul_nonneg (mul_nonneg (mul_nonneg hK hB) hG) (div_nonneg hv hτ.le)
  apply (ENNReal.ofReal_le_ofReal_iff hR).mp
  calc
    _ ≤ d * (g * H) := h.trans_eq (mul_assoc _ _ _)
    _ ≤ ENNReal.ofReal (K / τ) * ENNReal.ofReal (B * G * v) := mul_le_mul' hd hH
    _ = _ := by rw [← ENNReal.ofReal_mul hD]; congr 1; ring

/-- Internal (#106). The difference of the tested actual and flat covariance
integrands gains a quarter power of the normalized lag on late sources. -/
theorem eventually_cutoffVariance_lateKernel_covariance_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∃ C > (0 : ℝ), ∀ {χ : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω]
      (I : Inputs S χ Ω) {ϰ T₀ s t : ℝ},
      T₀ ≤ 1 → roughDataWeightOf ϰ ∈ Icc (0 : ℝ) (1 / 2) → I.Admissible C₀ ϰ T₀ →
      0 < s → s < t → t ≤ I.T → t - s ≤ s → ∀ (x y : Torus2) (u v : NoiseSpace 𝔤 V),
      let p := torusHeatKernel (t - s) (x - y)
      let K := yKernel I.q I.p s y t x
      |inner ℝ (K.adjoint u) (K.adjoint v) - p ^ 2 * inner ℝ u v| ≤
        (C * (I.T ^ (-deltaLossOf ϰ)) ^ 2 * p * (((t - s) / I.T) ^ (1 / 4 : ℝ) / (t - s))) *
          (‖u‖ * ‖v‖) := by
  obtain ⟨φ, r, hr, hφ, hNear, hSect⟩ := eventually_cutoffVariance_sectorKernel_comparison S
  obtain ⟨D, hD, hFactors⟩ := variance_lateFactors_le S
  obtain ⟨A, hA, hHeat⟩ := exists_torusHeatKernel_le_gaussian_of_le_one
  filter_upwards [hSect, eventually_ge_atTop (2 * ‖S.bracket.toContinuousBilinearMap‖)]
    with C₀ hSect hC₀
  obtain ⟨B, c, hB, hc, hSect⟩ := hSect
  let C := B * D + 8 * A / r ^ 2
  have hCut : 0 ≤ 8 * A / r ^ 2 := div_nonneg (mul_nonneg (by norm_num) hA.le) (sq_nonneg _)
  have hC : 0 < C := add_pos_of_pos_of_nonneg (mul_pos hB hD) hCut
  refine ⟨3 * C, mul_pos (by norm_num) hC, ?_⟩
  intro χ Ω _ I ϰ T₀ s t hT₀ hα hI hs hst ht hLag x y u v p K
  let T := I.T
  let G := T ^ (-deltaLossOf ϰ)
  let τ : ℝ := t - s
  let w := (τ / T) ^ (1 / 4 : ℝ)
  have hτ : 0 < τ := sub_pos.mpr hst
  have hT : 0 < T := hI.2.2.1.1
  have hT₁ : T ≤ 1 := hI.2.2.1.2.trans hT₀
  have hτT : τ ≤ T := (sub_le_self _ hs.le).trans ht
  have hG₀ : 0 ≤ G := Real.rpow_nonneg hT.le _
  have hw : 0 ≤ w := Real.rpow_nonneg (div_nonneg hτ.le hT.le) _
  have hC₀' : 0 ≤ C₀ := (variance_bracket_threshold_nonneg S).trans hC₀
  have hG : 1 ≤ G := ENNReal.one_le_ofReal.mp
    ((one_le_gronwallFactor hC₀' (fun u => curvature S (I.B u)) s t).trans
      (cutoffVariance_gronwall_le_loss I hC₀' hI hs.le ht))
  have hFlow : IsYMFlowOn S (Ioc 0 T) I.B := hI.2.2.2.2.1.1.2.1
  have hLoss : lossFactor S C₀ ϰ T I.B ≤ ENNReal.ofReal G := hI.2.2.2.2.2.1
  obtain ⟨L, hL, hCurv, hPol⟩ := hFactors hC₀' hFlow hLoss hα hs hst ht hLag
  let H := ENNReal.ofReal (varianceValueNumerator S I.B T (roughDataWeightOf ϰ) L s t)
  let F := fun u => curvature S (I.B u)
  let Gr := gronwallFactor C₀ F s t
  let Pol := H * (1 + curvNorm S I.B F s t 0) + curvNorm S I.B F s t 1
  have hPol' : Gr * Pol ≤ ENNReal.ofReal (D * G * w) := hPol
  have hH : H ≤ ENNReal.ofReal (D * G * w) := by
    have hFirst : H ≤ H * (1 + curvNorm S I.B F s t 0) :=
      le_mul_of_one_le_right' le_self_add
    have hNext : Pol ≤ Gr * Pol := le_mul_of_one_le_left' (one_le_gronwallFactor hC₀' F s t)
    exact (hFirst.trans le_self_add).trans (hNext.trans hPol')
  let y₀ := centredCellLift 0 y
  have hLift : torusProj y₀ = y := torusProj_centredCellLift _ _
  let d := centredCellLift y₀ x - y₀
  let hBc := hFlow.1.continuousOn.mono (prod_mono
    (show Icc s T ⊆ Ioc 0 T from fun _ hu => ⟨hs.trans_le hu.1, hu.2⟩) Subset.rfl)
  let R := transportAlongRay S.bracket S.inner_bracket_left hBc y₀ τ d 1
  let P := transportAlongRay (higgsAct S) S.inner_rhoStar_left hBc y₀ τ d 1
  let k := p * φ d
  let Q := yEndSum (oneFormHeatKernel R) P
  let e := ENNReal.ofReal (B * (Real.exp (-(c * dist x y ^ 2 / τ)) / τ))
  have hq := hI.2.2.2.2.2.2.1
  have hp := hI.2.2.2.2.2.2.2.2
  have ha : roughDataWeightOf ϰ ∈ Icc (0 : ℝ) 1 := ⟨hα.1, hα.2.trans (by norm_num)⟩
  have hCmp := hSect hs hst ht hT₁ ha hL hFlow hCurv hq hp 1 y₀ x
  have hcQ : ENNReal.ofReal ‖I.q s y t x - k • oneFormHeatKernel R‖ ≤ e * Gr * Pol := by
    simpa only [abs_one, mul_one, one_smul, one_mul, hLift, e, Gr, Pol, H,
      varianceValueNumerator, k, p, τ, R, d, T, F] using hCmp.1
  have hcP : ENNReal.ofReal ‖I.p s y t x - k • P‖ ≤ e * 1 * H := by
    rw [mul_one]
    simpa only [abs_one, mul_one, one_smul, one_mul, hLift, e, H,
      varianceValueNumerator, k, p, τ, P, d, T] using hCmp.2
  have he : e ≤ ENNReal.ofReal (B / τ) := ENNReal.ofReal_le_ofReal (by
    rw [← mul_div_assoc]
    exact variance_flat_heat_le_div hB.le hτ (neg_nonpos.mpr
      (div_nonneg (mul_nonneg hc.le (sq_nonneg _)) hτ.le)))
  have hConn : ‖I.q s y t x - k • oneFormHeatKernel R‖ ≤ (B * D) * G * (w / τ) :=
    variance_kernel_error_of_factors hB.le hD.le hG₀ hw hτ hcQ he hPol'
  have hHiggs : ‖I.p s y t x - k • P‖ ≤ (B * D) * G * (w / τ) :=
    variance_kernel_error_of_factors hB.le hD.le hG₀ hw hτ hcP he (by simpa only [one_mul] using hH)
  have hErr : ‖K - k • Q‖ ≤ C * G * (w / τ) := by
    change ‖yEndSum (I.q s y t x) (I.p s y t x) - k • yEndSum (oneFormHeatKernel R) P‖ ≤ _
    rw [variance_yEndSum_sub_smul]
    apply (variance_yEndSum_norm_le _ _ hConn hHiggs).trans
    gcongr
    exact le_add_of_nonneg_right hCut
  have hdp : τ ∈ Icc 0 (T - s) := ⟨hτ.le, sub_le_sub_right ht s⟩
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hRay : ∀ z : Y, ‖Q z‖ = ‖z‖ := variance_jointRay_norm_map R P
    (norm_transportAlongRay_apply S.bracket S.inner_bracket_left hBc y₀ d hdp h1)
    (norm_transportAlongRay_apply (higgsAct S) S.inner_rhoStar_left hBc y₀ d hdp h1)
  have hNorm : ‖d‖ = ‖x - y‖ := by
    change ‖centredCellLift y₀ x - y₀‖ = _
    rw [norm_centredCellLift_sub, hLift]
  have hp₀ : 0 ≤ p := (torusHeatKernel_pos hτ _).le
  have hk : 0 ≤ k := mul_nonneg hp₀ (hφ d).1
  have hkp : k ≤ p := mul_le_of_le_one_right hp₀ (hφ d).2
  have hSpatial : p ^ 2 - k ^ 2 ≤ C * p * (w / τ) := by
    refine (variance_flat_cutoff_error_le (x - y) hA.le hr hτ hτT hT₁
      (fun hz => hNear d (hNorm ▸ hz)) (hHeat hτ (hτT.trans hT₁) _)).trans ?_
    gcongr
    exact le_add_of_nonneg_left (mul_nonneg hB.le hD.le)
  exact variance_abs_gram_late K Q hG hk hkp (variance_bareKernel_le I hC₀ hI hs hst ht x y)
    hRay hErr hSpatial u v

/-- Internal (#106). A crude covariance bound on a positive gap. It supplies
the early-source estimate where the lag is comparable to terminal time. -/
theorem exists_cutoffVariance_earlyKernel_covariance_le (S : YMHSetting n 𝔤 V) :
    ∃ C > (0 : ℝ), ∀ {χ : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω)
      {C₀ ϰ T₀ s t : ℝ}, 2 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ →
      T₀ ≤ 1 → I.Admissible C₀ ϰ T₀ → 0 < s → s < t → t ≤ I.T →
      ∀ (x y : Torus2) (u v : NoiseSpace 𝔤 V),
      let p := torusHeatKernel (t - s) (x - y)
      let K := yKernel I.q I.p s y t x
      |inner ℝ (K.adjoint u) (K.adjoint v) - p ^ 2 * inner ℝ u v| ≤
        (C * (I.T ^ (-deltaLossOf ϰ)) ^ 2 * p / (t - s)) * (‖u‖ * ‖v‖) := by
  obtain ⟨A, hA, hHeat⟩ := exists_torusHeatKernel_le_gaussian_of_le_one
  refine ⟨2 * A, mul_pos zero_lt_two hA, ?_⟩
  intro χ Ω _ I C₀ ϰ T₀ s t hC₀ hT₀ hI hs hst ht x y u v p K
  let G := I.T ^ (-deltaLossOf ϰ)
  have hτ : 0 < t - s := sub_pos.mpr hst
  have hT₁ : I.T ≤ 1 := hI.2.2.1.2.trans hT₀
  have hCut : t - s ≤ 1 := ((sub_le_self _ hs.le).trans ht).trans hT₁
  have hC₀' : 0 ≤ C₀ := (variance_bracket_threshold_nonneg S).trans hC₀
  have hG : 1 ≤ G := ENNReal.one_le_ofReal.mp
    ((one_le_gronwallFactor hC₀' (fun u => curvature S (I.B u)) s t).trans
      (cutoffVariance_gronwall_le_loss I hC₀' hI hs.le ht))
  have hp₀ : 0 ≤ p := (torusHeatKernel_pos hτ _).le
  have hp : p ≤ A / (t - s) := (hHeat hτ hCut _).trans
    (variance_flat_heat_le_div hA.le hτ (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg ‖x - y‖)) (mul_nonneg (by norm_num) hτ.le)))
  have hK : ‖K‖ ≤ G * p := variance_bareKernel_le I hC₀ hI hs hst ht x y
  refine (variance_abs_gram_early K hG hp₀ hK u v).trans ?_
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (norm_nonneg u) (norm_nonneg v))
  calc
    2 * G ^ 2 * p ^ 2 = (2 * G ^ 2 * p) * p := by ring
    _ ≤ (2 * G ^ 2 * p) * (A / (t - s)) :=
      mul_le_mul_of_nonneg_left hp (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) hp₀)
    _ = _ := by ring

end KernelComparison

end YangMillsGlobal.Proofs.CutoffEnhancement

end
