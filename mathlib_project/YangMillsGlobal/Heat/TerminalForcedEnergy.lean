/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.CurvNorm.GronwallFactor
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Heat.IteratedCovariantKernelComparison
public import YangMillsGlobal.Heat.KernelCurvatureDifference
public import YangMillsGlobal.YMFlow.Defs
public import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.ContinuousMap.Compact
import YangMillsGlobal.Heat.CurvatureGradientLocalization
import YangMillsGlobal.Heat.CurvatureKernelBounds
import YangMillsGlobal.Heat.CurvatureKernelWordEvolution
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvaturePotentialWordLeibniz
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.KernelRowBounds
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.Monotonicity
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.TransportParametrix
import YangMillsGlobal.YMFlow.FlatHeat.KernelFisher
import YangMillsGlobal.YMFlow.FlatHeat.TorusTranslation
import YangMillsGlobal.YMFlow.Gauge.ChartSmoothBootstrap
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantGradientEnergy

/-! # Terminal forced energy

Backward-caloric weights and divergence forcing on the torus, and the time-weighted
gradient estimate for a forced covariant heat equation. See `Yang-Mills_Global.tex`
L4098–4108, L4202–4218, L6115–6128 and L6980–6986. -/

public section

namespace YangMillsGlobal.Proofs

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Topology

variable {n : ℕ} {𝔤 E V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Squared flat heat-row slice `∫ p(b − r, x − y) |u(r, y)|² dy` in `[0, ∞]`. -/
@[expose] noncomputable def heatRowSliceSq {W : Type*} [Norm W]
    (b : ℝ) (x : Torus2) (u : ℝ → Torus2 → W) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ y : Torus2, ENNReal.ofReal (torusHeatKernel (b - r) (x - y) * ‖u r y‖ ^ 2)

/-- Lag-weighted heat-row energy and dissipation of all ordered words of length `k`. -/
@[expose] noncomputable def heatRowWordEnergy
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (u : ℝ → Torus2 → E) (a b : ℝ) (x : Torus2) (k : ℕ) : ℝ≥0∞ :=
  ((covariantDerivativeWords k).map fun w =>
    let v (r : ℝ) := covariantDerivativeWord act (B r) (u r) w
    let weight (r : ℝ) := ENNReal.ofReal ((r - a) ^ k)
    essSup (fun r => (weight r * heatRowSliceSq b x v r) ^ (1 / 2 : ℝ))
        (volume.restrict (Ioo a b)) +
      (∫⁻ r in Ioo a b, weight r *
        ∑ j : Fin 2, heatRowSliceSq b x (fun s => covD act (B s) j (v s)) r) ^
        (1 / 2 : ℝ)).sum

/-- The forcing norm `N_k(G)` of TeX L6075–6078, shifted to the slab `[a, b]`. -/
@[expose] noncomputable def terminalForcingNorm
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (G : ℝ → Torus2 → E) (a b : ℝ) (k : ℕ) : ℝ≥0∞ :=
  let g (w : List (Fin 2)) (r : ℝ) :=
    ⨆ y : Torus2, ENNReal.ofReal ‖covariantDerivativeWord act (B r) (G r) w y‖
  let f (j : ℕ) (w : List (Fin 2)) (r : ℝ) :=
    ENNReal.ofReal ((r - a) ^ (((j : ℝ) + 1) / 2)) * g w r
  (∫⁻ r in Ioo a b, g [] r) +
    ∑ j ∈ Finset.range k, ((covariantDerivativeWords j).map fun w =>
      (∫⁻ r in Ioo a b, (f j w r) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
        (⨆ d : Ioc a b, ∫⁻ r in Ioo a (d : ℝ),
          ENNReal.ofReal (((d : ℝ) - r) ^ (-(1 / 2 : ℝ))) * f j w r)).sum

/-- TeX L4098–4108, L4142–4169, L4202–4218 and L6096–6128. Differentiate the weighted
energy and move each forcing derivative onto the test section and the weight by
covariant integration by parts. -/
theorem weightedBackwardCaloric_divergence_energy_identity
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) :
  (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
  ∀ {a l c α : ℝ}, a < l → l < c →
  ∀ {B : ℝ → Torus2 → OneFormVal 𝔤} {u G : ℝ → Torus2 → E}
    {H : Fin 2 → ℝ → Torus2 → E} {K : ℝ → Torus2 → ℝ},
    ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2)) (Icc l c ×ˢ univ) →
    ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => G q.1 (torusProj q.2)) (Icc l c ×ˢ univ) →
    (∀ j, ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => H j q.1 (torusProj q.2))
      (Icc l c ×ˢ univ)) →
    ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => K q.1 (torusProj q.2)) (Icc l c ×ˢ univ) →
    (∀ r ∈ Ioo l c, ∀ y, HasDerivAt (fun s => K s y) (-flatLap (K r) y) r) →
    IsClassicalSolOn (fun r f y =>
      covLap act (B r) f y + G r y + ∑ j, covD act (B r) j (H j r) y) (Icc l c) u →
      let J (r : ℝ) := (1 / 2 : ℝ) * ∫ y, K r y * ‖u r y‖ ^ 2
      let D (r : ℝ) := ∫ y, K r y * ∑ j : Fin 2, ‖covD act (B r) j (u r) y‖ ^ 2
      let A (r : ℝ) := ∫ y, K r y * inner ℝ (G r y) (u r y)
      let I (r : ℝ) := ∫ y, ∑ j : Fin 2,
        (K r y * inner ℝ (H j r y) (covD act (B r) j (u r) y) +
          torusPartial j (K r) y * inner ℝ (H j r y) (u r y))
      (c - a) ^ α * J c + (∫ r in l..c, (r - a) ^ α * D r) =
        (l - a) ^ α * J l +
          ∫ r in l..c, α * (r - a) ^ (α - 1) * J r + (r - a) ^ α * (A r - I r) := by
  intro hskew a l c α hal hlc B u G H K hB hG hH hK hKd hu
  let I := Icc l c
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have slice {f : ℝ → Torus2 → ℝ}
      (hf : Continuous (fun p : I × Torus2 => f p.1 p.2)) {r : ℝ} (hr : r ∈ I) :
      Continuous (f r) := hf.comp (continuous_const (y := (⟨r, hr⟩ : I))
        |>.prodMk continuous_id)
  have intOn {f : ℝ → Torus2 → ℝ} (hf : Continuous (fun p : I × Torus2 => f p.1 p.2)) :
      ContinuousOn (fun r => ∫ y, f r y) I := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun r : I => ∫ y, f r y)
    simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
      (μ := (volume : Measure Torus2)) (s := univ) (f := fun (r : I) y => f r y)
      hf isCompact_univ
  have int {f : Torus2 → ℝ} (hf : Continuous f) : Integrable f volume :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  let F (r : ℝ) (y : Torus2) := G r y + ∑ j, covD act (B r) j (H j r) y
  let ut (r : ℝ) (y : Torus2) := covLap act (B r) (u r) y + F r y
  let Kt (r : ℝ) (y : Torus2) := -flatLap (K r) y
  have hu₂ : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2))
      (I ×ˢ univ) := hu.1.of_le (by simp)
  have huc := continuous_torusLift_slab (f := u) hu₂.continuousOn
  have hKc := continuous_torusLift_slab (f := K) hK.continuousOn
  have hGc := continuous_torusLift_slab (f := G) hG
  have hHc (j : Fin 2) := continuous_torusLift_slab (f := H j) (hH j).continuousOn
  have hKp (j : Fin 2) := contDiffOn_torusPartial_lift (f := K) hlc (m := 1)
    (by simpa only [one_add_one_eq_two] using hK) j
  have hKtc : Continuous (fun p : I × Torus2 => Kt p.1 p.2) := by
    apply Continuous.neg
    refine continuous_finsetSum _ (fun j _ => ?_)
    exact continuous_torusLift_slab (f := fun r => torusPartial j (torusPartial j (K r)))
      (contDiffOn_torusPartial_lift
      (f := fun r => torusPartial j (K r)) hlc (m := 0) (by simpa using hKp j)
      j).continuousOn
  have hDu (j : Fin 2) := contDiffOn_covD_torusLift act hlc (m := 1)
    (B := B) (u := u) hB (by simpa only [one_add_one_eq_two] using hu₂) j
  have hDuc (j : Fin 2) := continuous_torusLift_slab
    (f := fun r => covD act (B r) j (u r)) (hDu j).continuousOn
  have hDHc (j : Fin 2) := continuous_torusLift_slab
    (f := fun r => covD act (B r) j (H j r))
    (contDiffOn_covD_torusLift act hlc (m := 0) (B := B) (u := H j)
      (hB.of_le (by simp)) (by simpa using hH j) j).continuousOn
  have hFc : Continuous (fun p : I × Torus2 => F p.1 p.2) :=
    hGc.add (continuous_finsetSum _ fun j _ => hDHc j)
  have hutc : Continuous (fun p : I × Torus2 => ut p.1 p.2) := by
    apply Continuous.add _ hFc
    refine continuous_finsetSum _ (fun j _ => ?_)
    exact continuous_torusLift_slab (f := fun r => covD act (B r) j (covD act (B r) j (u r)))
      (contDiffOn_covD_torusLift act hlc (m := 0)
      (B := B) (u := fun r => covD act (B r) j (u r))
      (hB.of_le (by simp)) (by simpa using hDu j) j).continuousOn
  let w (r : ℝ) := (r - a) ^ α
  let dw (r : ℝ) := α * (r - a) ^ (α - 1)
  have hpos (r : ℝ) (hr : r ∈ I) : 0 < r - a := sub_pos.mpr (hal.trans_le hr.1)
  have hw : ContinuousOn w I :=
    (continuousOn_id.sub continuousOn_const).rpow_const fun r hr => Or.inl (hpos r hr).ne'
  have hdw : ContinuousOn dw I :=
    ((continuousOn_id.sub continuousOn_const).rpow_const
      fun r hr => Or.inl (hpos r hr).ne').const_mul _
  have hwd (r : ℝ) (hr : r ∈ Ioo l c) : HasDerivAt w (dw r) r := by
    simpa only [w, dw, id_eq, one_mul] using
      ((hasDerivAt_id r).sub_const a).rpow_const
        (p := α) (Or.inl (hpos r (Ioo_subset_Icc_self hr)).ne')
  let Q (r : ℝ) := ∫ y, K r y * ‖u r y‖ ^ 2
  let P (r : ℝ) := ∫ y, K r y * inner ℝ (u r y) (F r y)
  let A (r : ℝ) := ∫ y, K r y * inner ℝ (G r y) (u r y)
  let Φ (j : Fin 2) (r : ℝ) (y : Torus2) :=
    K r y * inner ℝ (H j r y) (covD act (B r) j (u r) y) +
      torusPartial j (K r) y * inner ℝ (H j r y) (u r y)
  let flux (r : ℝ) := ∫ y, ∑ j, Φ j r y
  have hQc : ContinuousOn Q I := intOn (hKc.mul (huc.norm.pow 2))
  have hPc : ContinuousOn P I := intOn (hKc.mul (huc.inner hFc))
  have hΦc (j : Fin 2) : Continuous (fun p : I × Torus2 => Φ j p.1 p.2) :=
    (hKc.mul ((hHc j).inner (hDuc j))).add
      ((continuous_torusLift_slab (f := fun r => torusPartial j (K r))
        (hKp j).continuousOn).mul ((hHc j).inner huc))
  -- Use the weighted test section K • u in the periodic integration by parts.
  have hP (r : ℝ) (hr : r ∈ I) : P r = A r - flux r := by
    let M (j : Fin 2) (y : Torus2) := K r y * inner ℝ (covD act (B r) j (H j r) y) (u r y)
    have hM (j : Fin 2) : Continuous (M j) :=
      slice (f := fun s y => K s y * inner ℝ (covD act (B s) j (H j s) y) (u s y))
        (hKc.mul ((hDHc j).inner huc)) hr
    have hibp (j : Fin 2) : (∫ y, M j y) = -(∫ y, Φ j r y) := by
      have hKs : ContDiff ℝ 1 (K r ∘ torusProj) :=
        contDiff_torusLift_slice (hK.of_le one_le_two) hr
      have hus : ContDiff ℝ 1 (u r ∘ torusProj) :=
        contDiff_torusLift_slice (hu₂.of_le one_le_two) hr
      have h := integral_inner_covD_eq_neg_of_skew act hskew (v := fun z => K r z • u r z)
        (contDiff_torusLift_slice hB hr) (contDiff_torusLift_slice (hH j) hr)
        (hKs.smul hus) j
      convert h using 1
      · apply integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [M, inner_smul_right]
      · congr 1
        apply integral_congr_ae (Eventually.of_forall fun y => ?_)
        rw [covD_smul_of_contDiff act (B r) hKs hus, inner_add_right,
          inner_smul_right, inner_smul_right]
        exact add_comm _ _
    have hAi : Integrable (fun y => K r y * inner ℝ (G r y) (u r y)) volume :=
      int (slice (f := fun s y => K s y * inner ℝ (G s y) (u s y))
        (hKc.mul (hGc.inner huc)) hr)
    have hsum : (∫ y, ∑ j, M j y) = -flux r := by
      rw [show flux r = ∫ y, ∑ j, Φ j r y from rfl,
        integral_finsetSum _ (fun j _ => int (hM j)),
        integral_finsetSum _ (fun j _ => int (slice (hΦc j) hr)),
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => hibp j
    calc
      P r = ∫ y, K r y * inner ℝ (G r y) (u r y) + ∑ j, M j y := by
        apply integral_congr_ae (Eventually.of_forall fun y => ?_)
        rw [show inner ℝ (u r y) (F r y) = inner ℝ (F r y) (u r y) from real_inner_comm _ _,
          show F r y = G r y + ∑ j, covD act (B r) j (H j r) y from rfl,
          inner_add_left, sum_inner, mul_add, Finset.mul_sum]
      _ = A r - flux r := by
        rw [integral_add hAi (int (continuous_finsetSum _ fun j _ => hM j)), hsum]
        rfl
  have hud (r : ℝ) (hr : r ∈ Ioo l c) (y : Torus2) :
      HasDerivAt (fun s => u s y) (ut r y) r := by
    simpa only [ut, F, ← add_assoc] using hu.2 r (by rwa [interior_Icc]) y
  have key := integral_timeWeighted_norm_sq_covHeat_identity act hskew hlc.le
    hKc hKtc huc hutc hFc hDuc hKd hud
    (fun _ hr => contDiff_torusLift_slice hB (Ioo_subset_Icc_self hr))
    (fun _ hr => contDiff_torusLift_slice hu₂ (Ioo_subset_Icc_self hr))
    (fun _ hr => contDiff_torusLift_slice hK (Ioo_subset_Icc_self hr))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) hw hwd
    ((hdw.mul hQc).intervalIntegrable_of_Icc hlc.le)
  dsimp only
  change w c * ((1 / 2 : ℝ) * Q c) + _ = w l * ((1 / 2 : ℝ) * Q l) +
    ∫ r in l..c, dw r * ((1 / 2 : ℝ) * Q r) + w r * (A r - flux r)
  have hReplace : (∫ r in l..c, dw r * ((1 / 2 : ℝ) * Q r) + w r * (A r - flux r)) =
      ∫ r in l..c, dw r * ((1 / 2 : ℝ) * Q r) + w r * P r := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hlc.le] at hr
    simp only [hP r hr]
  have hSplit := intervalIntegral.integral_add (μ := volume)
    ((hdw.mul (hQc.const_mul (1 / 2))).intervalIntegrable_of_Icc hlc.le)
    ((hw.mul hPc).intervalIntegrable_of_Icc hlc.le)
  simp only [Pi.mul_apply] at hSplit
  rw [hReplace, hSplit]
  have hhalf : (∫ r in l..c, dw r * ((1 / 2 : ℝ) * Q r)) =
      (1 / 2 : ℝ) * ∫ r in l..c, dw r * Q r := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    ring
  rw [hhalf]
  change w c * Q c + 2 * (∫ r in l..c, _) =
    w l * Q l + (∫ r in l..c, dw r * Q r) + 2 * (∫ r in l..c, w r * P r) at key
  linear_combination (1 / 2 : ℝ) * key

/-- TeX L6980–6986 and L4159–4171. Commute the first word, leaving the entire
forcing in the flux. Apply constant-row energy and take the initial limit
along a sequence selected by the unweighted gradient dissipation. -/
theorem exists_weighted_covariantGradient_energy_le_of_forced
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) :
  (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
  (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
  ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 0 < T →
    ∀ {B : ℝ → Torus2 → OneFormVal 𝔤} {u H : ℝ → Torus2 → E},
      IsYMFlowOn S (Ioc 0 T) B →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => H q.1 (torusProj q.2))
        (Ioc 0 T ×ˢ univ) →
      IsClassicalSolOn (fun r f y => covLap act (B r) f y + H r y) (Ioc 0 T) u →
      let D (j : ℕ) (r : ℝ) := ∫⁻ y : Torus2,
        ((covariantDerivativeWords j).map fun w =>
          ENNReal.ofReal (‖covariantDerivativeWord act (B r) (u r) w y‖ ^ 2)).sum
      let μ : Measure ℝ := volume.restrict (Ioo 0 T)
      let F := curvNorm S B (fun r => curvature S (B r)) 0 T 0
      essSup (fun r => (ENNReal.ofReal r * D 1 r) ^ (1 / 2 : ℝ)) μ +
          (∫⁻ r, ENNReal.ofReal r * D 2 r ∂μ) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal C *
          ((1 + F) * (∫⁻ r, D 1 r ∂μ) ^ (1 / 2 : ℝ) +
            (∫⁻ r, ENNReal.ofReal r *
              (∫⁻ y : Torus2, ENNReal.ofReal (‖H r y‖ ^ 2)) ∂μ) ^ (1 / 2 : ℝ)) := by
  intro hact hskew
  obtain ⟨C, hC, hEnergy⟩ := exists_rough_start_weighted_gradient_energy_internal S act hact hskew
  refine ⟨C, hC, ?_⟩
  intro T hT B u H hB hH hu
  dsimp only
  -- Place u in the first component and subtract the curvature potential in the forcing.
  let embed : E →L[ℝ] OneFormVal E :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => E)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i =>
        if i = 0 then ContinuousLinearMap.id ℝ E else 0)
  have hEmbed (v : E) (i : Fin 2) : embed v i = if i = 0 then v else 0 := by
    change (if i = 0 then ContinuousLinearMap.id ℝ E else 0) v = _
    split <;> rfl
  let U (r : ℝ) (y : Torus2) := embed (u r y)
  let P (r : ℝ) (y : Torus2) := curvatureHeatPotential S act (B r) y (U r y)
  let G (r : ℝ) (y : Torus2) := embed (H r y) - P r y
  have hUc := embed.contDiff.comp_contDiffOn hu.1
  have hU : IsClassicalSolOn (fun r f y => covLapCurv S act (B r) f y + G r y)
      (Ioc 0 T) U := by
    refine ⟨hUc, fun r hr y => ?_⟩
    apply (embed.hasFDerivAt.comp_hasDerivAt r (hu.2 r hr y)).congr_deriv
    have hP : (2 : ℝ) • curvAct S act (B r) y (U r y) = P r y :=
      (curvatureHeatPotential_apply S act (B r) y (U r y)).symm
    have hCancel : P r y + (embed (H r y) - P r y) = embed (H r y) := by abel
    simp only [covLapCurv, hP, G, add_assoc, hCancel, map_add]
    congr 1
    apply PiLp.ext
    intro i
    change (embed (covLap act (B r) (u r) y)) i =
      covLap act (B r) (fun z => U r z i) y
    by_cases hi : i = 0
    · simp only [U, hEmbed, ite_eq_left hi]
    · simp [U, hEmbed, hi, covLap, covD, torusPartial]
  have hPi (j : Fin 2) : ContDiffOn ℝ 1
      (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2) j) (Ioc 0 T ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp_contDiffOn
      (hB.1.of_le (by simp))
  have hPartial (i j : Fin 2) := contDiffOn_torusPartial_Ioc
    (f := fun r y => B r y j) (m := 1)
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp_contDiffOn
      (hB.1.of_le (by simp))) i
  have hF (i j : Fin 2) : ContDiffOn ℝ 1
      (fun q : ℝ × (Fin 2 → ℝ) => curvature S (B q.1) (torusProj q.2) i j)
      (Ioc 0 T ×ˢ univ) :=
    ((hPartial i j).sub (hPartial j i)).add
      ((S.bracket.toContinuousBilinearMap.contDiff.comp_contDiffOn (hPi i)).clm_apply (hPi j))
  have hP : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => P q.1 (torusProj q.2))
      (Ioc 0 T ×ˢ univ) := by
    apply contDiffOn_piLp'
    intro i
    simp only [P, curvatureHeatPotential_apply_component, curvatureContraction]
    exact (ContDiffOn.sum fun j _ =>
      (act.toContinuousBilinearMap.contDiff.comp_contDiffOn (hF i j)).clm_apply
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) j).contDiff.comp_contDiffOn
          (hUc.of_le (by simp)))).const_smul (2 : ℝ)
  have hG : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => G q.1 (torusProj q.2))
      (Ioc 0 T ×ˢ univ) :=
    (embed.contDiff.comp_contDiffOn (hH.of_le (by simp))).sub hP
  let D (j : ℕ) (r : ℝ) := ∫⁻ y : Torus2,
    ((covariantDerivativeWords j).map fun w =>
      ENNReal.ofReal (‖covariantDerivativeWord act (B r) (u r) w y‖ ^ 2)).sum
  let L (r : ℝ) := ∫⁻ y : Torus2, ENNReal.ofReal (‖H r y‖ ^ 2)
  let W (r : ℝ) := covariantGradientOneForm act (B r) (U r)
  have hW₀ (r : ℝ) (j : Fin 2) :
      (fun y => W r y 0 j) = covD act (B r) j (u r) := by
    funext y
    change covD act (B r) j (fun z => embed (u r z) 0) y = _
    simp only [hEmbed, ite_true]
  have hW₁ (r : ℝ) (j : Fin 2) : (fun y => W r y 1 j) = fun _ => 0 := by
    funext y
    change covD act (B r) j (fun z => embed (u r z) 1) y = 0
    simp [hEmbed, covD, torusPartial]
  have hFirst (r : ℝ) :
      (∫⁻ y, ENNReal.ofReal (‖W r y‖ ^ 2)) = D 1 r := by
    apply lintegral_congr
    intro y
    simp (disch := positivity) only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
      congrFun (hW₀ r 0), congrFun (hW₀ r 1), congrFun (hW₁ r 0), congrFun (hW₁ r 1),
      norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, ENNReal.ofReal_add,
      covariantDerivativeWords, covariantDerivativeWord, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have hSecond (r : ℝ) :
      (∫⁻ y, ENNReal.ofReal (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
        ‖covD act (B r) j (fun z => W r z i k) y‖ ^ 2)) = D 2 r := by
    apply lintegral_congr
    intro y
    have hzero (j : Fin 2) : covD act (B r) j (fun _ => (0 : E)) y = 0 := by
      simp [covD, torusPartial]
    let value (j k : Fin 2) :=
      ENNReal.ofReal (‖covD act (B r) j (covD act (B r) k (u r)) y‖ ^ 2)
    change _ = value 0 0 + (value 1 0 + (value 0 1 + (value 1 1 + 0)))
    simp (disch := positivity) only [Fin.sum_univ_two, hW₀, hW₁, hzero, norm_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, ENNReal.ofReal_add, value]
    ac_rfl
  have hForce (r : ℝ) :
      (∫⁻ y, ENNReal.ofReal (‖P r y + G r y‖ ^ 2)) = L r := by
    apply lintegral_congr
    intro y
    simp [P, G, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hEmbed]
  let q (r : ℝ) := (ENNReal.ofReal r * D 1 r) ^ (1 / 2 : ℝ)
  let d := (∫⁻ r in Ioc 0 T, ENNReal.ofReal r * D 2 r) ^ (1 / 2 : ℝ)
  let R := ENNReal.ofReal C *
    ((1 + curvNorm S B (fun r => curvature S (B r)) 0 T 0) *
      (∫⁻ r in Ioc 0 T, D 1 r) ^ (1 / 2 : ℝ) +
      (∫⁻ r in Ioc 0 T, ENNReal.ofReal r * L r) ^ (1 / 2 : ℝ))
  rw [restrict_Ioo_eq_restrict_Ioc]
  change essSup q (volume.restrict (Ioc 0 T)) + d ≤ R
  have hBound (t : Ioc 0 T) : q t + d ≤ R := by
    have h := hEnergy hT hB hU hG t t.property
    dsimp only [q, d, R]
    simp_rw [← hFirst, ← hSecond, ← hForce]
    exact h
  have hSup : essSup q (volume.restrict (Ioc 0 T)) ≤ ⨆ t : Ioc 0 T, q t :=
    essSup_le_of_ae_le _ (ae_restrict_of_forall_mem measurableSet_Ioc
      fun r hr => le_iSup (fun t : Ioc 0 T => q t) ⟨r, hr⟩)
  let : Nonempty (Ioc 0 T) := ⟨⟨T, hT, le_rfl⟩⟩
  exact (add_le_add hSup (le_refl d)).trans (by
    rw [ENNReal.iSup_add]
    exact iSup_le hBound)

/-- Row energy and terminal pointwise bound of a forced solution at word order `k`. -/
@[expose] def terminalForcedWordEstimate (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (u G : ℝ → Torus2 → E)
    (a b : ℝ) (loss : ℝ≥0∞) (k : ℕ) : Prop :=
  ∀ x : Torus2,
    let rhs := loss * terminalForcingNorm act B G a b k
    heatRowWordEnergy act B u a b x k ≤ rhs ∧
      ENNReal.ofReal ((b - a) ^ ((k : ℝ) / 2) *
        ((covariantDerivativeWords k).map fun w =>
          ‖covariantDerivativeWord act (B b) (u b) w x‖).sum) ≤ rhs

section TerminalRow

open scoped Interval

-- Keep the pole fixed and exhaust the open time slab by earlier cutoffs.
private theorem terminalRow_pullback {b c : ℝ} (hcb : c < b) (a : ℝ) (x : Torus2) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => torusHeatKernel (b - q.1) (x - torusProj q.2))
      (Icc a c ×ˢ univ) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let P (q : ℝ × (Fin 2 → ℝ)) := (b - q.1, ξ - q.2)
  have hP : ContDiff ℝ (⊤ : ℕ∞) P :=
    (contDiff_const.sub contDiff_fst).prodMk (contDiff_const.sub contDiff_snd)
  have h := contDiffOn_torusHeatKernel_lift.comp hP.contDiffOn
    (s := Icc a c ×ˢ (univ : Set (Fin 2 → ℝ)))
    (fun q hq => ⟨sub_pos.mpr (hq.1.2.trans_lt hcb), mem_univ _⟩)
  convert h using 1
  funext q
  apply congrArg (torusHeatKernel (b - q.1))
  funext i
  exact (AddCircle.coe_sub (2 * Real.pi) (ξ i) (q.2 i)).symm

private theorem terminalRow_partial_reflect (f : Torus2 → ℝ) (j : Fin 2) (x y : Torus2) :
    torusPartial j (fun z => f (x - z)) y = -torusPartial j f (x - y) := by
  have heq : (fun t : ℝ => f (x - (y + Pi.single j (t : AddCircle (2 * Real.pi))))) =
      (fun t : ℝ => f (x - y + Pi.single j ((-t : ℝ) : AddCircle (2 * Real.pi)))) := by
    funext t
    simp only [AddCircle.coe_neg, Pi.single_neg]
    congr 1
    abel
  unfold torusPartial
  rw [heq]
  simpa only [neg_zero] using
    deriv_comp_neg (fun t : ℝ => f (x - y + Pi.single j (t : AddCircle (2 * Real.pi)))) 0

private theorem terminalRow_hasDerivAt {b r : ℝ} (hr : r < b) (x y : Torus2) :
    HasDerivAt (fun s => torusHeatKernel (b - s) (x - y))
      (-flatLap (fun z => torusHeatKernel (b - r) (x - z)) y) r := by
  let f := torusHeatKernel (b - r)
  have hLap : flatLap (fun z => f (x - z)) y = flatLap f (x - y) := by
    unfold flatLap
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show torusPartial j (fun z => f (x - z)) =
      fun z => -torusPartial j f (x - z) from funext (terminalRow_partial_reflect f j x)]
    rw [show torusPartial j (fun z => -torusPartial j f (x - z)) y =
        -torusPartial j (fun z => torusPartial j f (x - z)) y from by
          unfold torusPartial
          exact deriv.neg]
    rw [terminalRow_partial_reflect, neg_neg]
  change HasDerivAt _ (-flatLap (fun z => f (x - z)) y) r
  rw [hLap]
  simpa only [Function.comp_def, mul_neg, mul_one, id_eq, f] using
    (hasDerivAt_torusHeatKernel_eq_flatLap (sub_pos.mpr hr) (x - y)).comp r
      ((hasDerivAt_id r).const_sub b)

private theorem terminalRow_integral_continuousOn {a c : ℝ} {f : ℝ → Torus2 → ℝ}
    (h : Continuous (fun p : Icc a c × Torus2 => f p.1 p.2)) :
    ContinuousOn (fun r => ∫ y, f r y) (Icc a c) := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun r : Icc a c => ∫ y, f r y)
  simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
    (μ := (volume : Measure Torus2)) (s := univ) (f := fun (r : Icc a c) y => f r y)
    h isCompact_univ

private theorem terminalRow_sqrt_integral_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hfn : 0 ≤ᵐ[μ] f) (hgn : 0 ≤ᵐ[μ] g) :
    (∫ y, f y * g y ∂μ) ≤
      Real.sqrt (∫ y, f y ^ 2 ∂μ) * Real.sqrt (∫ y, g y ^ 2 ∂μ) := by
  have hp : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using
    integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      hfn hgn (hp ▸ hf) (hp ▸ hg)

private theorem terminalRow_memLp_two {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] [CompactSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : Continuous f) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
    ((hf.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))

omit [FiniteDimensional ℝ E] in
private theorem terminalRow_integral_inner_le {K : Torus2 → ℝ} {v F : Torus2 → E}
    (hK : Continuous K) (hKn : ∀ y, 0 ≤ K y) (hv : Continuous v) (hF : Continuous F) :
    (∫ y, K y * inner ℝ (F y) (v y)) ≤
      Real.sqrt (∫ y, K y * ‖F y‖ ^ 2) * Real.sqrt (∫ y, K y * ‖v y‖ ^ 2) := by
  let p (y : Torus2) := Real.sqrt (K y) * ‖F y‖
  let q (y : Torus2) := Real.sqrt (K y) * ‖v y‖
  have hp : Continuous p := (Real.continuous_sqrt.comp hK).mul hF.norm
  have hq : Continuous q := (Real.continuous_sqrt.comp hK).mul hv.norm
  have hH := terminalRow_sqrt_integral_le (terminalRow_memLp_two (μ := volume) hp)
    (terminalRow_memLp_two hq) (ae_of_all _ (fun y => by dsimp [p]; positivity))
    (ae_of_all _ (fun y => by dsimp [q]; positivity))
  have hp2 : (fun y => p y ^ 2) = fun y => K y * ‖F y‖ ^ 2 := by
    funext y
    exact (mul_pow _ _ 2).trans (by rw [Real.sq_sqrt (hKn y)])
  have hq2 : (fun y => q y ^ 2) = fun y => K y * ‖v y‖ ^ 2 := by
    funext y
    exact (mul_pow _ _ 2).trans (by rw [Real.sq_sqrt (hKn y)])
  rw [hp2, hq2] at hH
  refine (integral_mono ((hK.mul (hF.inner hv)).integrable_of_hasCompactSupport
    (.of_compactSpace _)) ((hp.mul hq).integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun y => ?_)).trans hH
  calc
    _ ≤ K y * (‖F y‖ * ‖v y‖) := mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (hKn y)
    _ = p y * q y := by
      dsimp only [p, q]
      rw [mul_mul_mul_comm, Real.mul_self_sqrt (hKn y)]

private theorem terminalRow_ofReal_sqrt {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal (Real.sqrt r) = ENNReal.ofReal r ^ (1 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hr (by norm_num)]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem terminalRow_slice_eq {a b : ℝ} {v : ℝ → Torus2 → E}
    (hv : Continuous (fun p : Icc a b × Torus2 => v p.1 p.2))
    {r : ℝ} (hr : r ∈ Icc a b) (hrb : r < b) (x : Torus2) :
    heatRowSliceSq b x v r =
      ENNReal.ofReal (∫ y, torusHeatKernel (b - r) (x - y) * ‖v r y‖ ^ 2) := by
  have hvr : Continuous (v r) := hv.comp
    (continuous_const (y := (⟨r, hr⟩ : Icc a b)) |>.prodMk continuous_id)
  have hK := continuous_of_continuous_comp_torusProj
    ((contDiff_torusLift_slice (f := fun s y => torusHeatKernel (b - s) (x - y))
      (terminalRow_pullback hrb a x) (right_mem_Icc.mpr hr.1)).continuous)
  unfold heatRowSliceSq
  symm
  apply ofReal_integral_eq_lintegral_ofReal (f := fun y =>
    torusHeatKernel (b - r) (x - y) * ‖v r y‖ ^ 2)
    ((hK.mul (hvr.norm.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _))
  exact ae_of_all _ fun y => mul_nonneg (torusHeatKernel_pos (sub_pos.mpr hrb) _).le (sq_nonneg _)

private theorem terminalRow_lintegral_le_of_cutoff {a b : ℝ} {D : ℝ → ℝ≥0∞} {M : ℝ≥0∞}
    (hab : a < b) (hD : ∀ c ∈ Ioo a b, (∫⁻ r in Ioo a c, D r) ≤ M) :
    (∫⁻ r in Ioo a b, D r) ≤ M := by
  obtain ⟨v, hmon, hmem, hlim⟩ := exists_seq_strictMono_tendsto' hab
  have hu : (⋃ i, Ioo a (v i)) = Ioo a b := by
    refine Subset.antisymm (iUnion_subset fun i => Ioo_subset_Ioo_right (hmem i).2.le) ?_
    intro r hr
    obtain ⟨i, hi⟩ := (hlim.eventually (Ioi_mem_nhds hr.2)).exists
    exact mem_iUnion.mpr ⟨i, hr.1, hi⟩
  rw [← hu, setLIntegral_iUnion_of_directed D (s := fun i => Ioo a (v i))]
  · exact iSup_le fun i => hD (v i) (hmem i)
  · exact (fun i j => ⟨max i j, Ioo_subset_Ioo_right (hmon.monotone (le_max_left i j)),
      Ioo_subset_Ioo_right (hmon.monotone (le_max_right i j))⟩)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
private theorem terminalRow_word_bounds
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {B : ℝ → Torus2 → OneFormVal 𝔤}
    {v : ℝ → Torus2 → E} {a b : ℝ} (hab : a < b) (x : Torus2) (k : ℕ)
    (hv : Continuous (fun p : Icc a b × Torus2 => v p.1 p.2))
    (hD : ∀ j, Continuous (fun p : Icc a b × Torus2 => covD act (B p.1) j (v p.1) p.2))
    {M : ℝ} (hM : 0 ≤ M)
    (hE : ∀ r ∈ Ioo a b,
      Real.sqrt ((r - a) ^ k * ∫ y, torusHeatKernel (b - r) (x - y) * ‖v r y‖ ^ 2) ≤ M)
    (hI : ∀ c ∈ Ioo a b, Real.sqrt (∫ r in a..c, (r - a) ^ k *
      ∫ y, torusHeatKernel (b - r) (x - y) * ∑ j : Fin 2, ‖covD act (B r) j (v r) y‖ ^ 2)
      ≤ M) :
    (essSup (fun r => (ENNReal.ofReal ((r - a) ^ k) * heatRowSliceSq b x v r) ^
      (1 / 2 : ℝ)) (volume.restrict (Ioo a b)) +
      (∫⁻ r in Ioo a b, ENNReal.ofReal ((r - a) ^ k) * ∑ j : Fin 2,
        heatRowSliceSq b x (fun s => covD act (B s) j (v s)) r) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal (2 * M)) ∧
    ENNReal.ofReal ((b - a) ^ ((k : ℝ) / 2) * ‖v b x‖) ≤ ENNReal.ofReal M := by
  let K (r : ℝ) (y : Torus2) := torusHeatKernel (b - r) (x - y)
  let e (r : ℝ) := (r - a) ^ k * ∫ y, K r y * ‖v r y‖ ^ 2
  let d (r : ℝ) := (r - a) ^ k * ∫ y, K r y * ∑ j : Fin 2, ‖covD act (B r) j (v r) y‖ ^ 2
  have hK (r : ℝ) (hr : r ∈ Ioo a b) (y : Torus2) : 0 ≤ K r y :=
    (torusHeatKernel_pos (sub_pos.mpr hr.2) _).le
  have hE₀ (r : ℝ) (hr : r ∈ Ioo a b) : 0 ≤ e r :=
    mul_nonneg (pow_nonneg (sub_nonneg.mpr hr.1.le) _)
      (integral_nonneg fun y => mul_nonneg (hK r hr y) (sq_nonneg _))
  have hD₀ (r : ℝ) (hr : r ∈ Ioo a b) : 0 ≤ d r :=
    mul_nonneg (pow_nonneg (sub_nonneg.mpr hr.1.le) _)
      (integral_nonneg fun y => mul_nonneg (hK r hr y) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hSup : essSup (fun r => (ENNReal.ofReal ((r - a) ^ k) * heatRowSliceSq b x v r) ^
      (1 / 2 : ℝ)) (volume.restrict (Ioo a b)) ≤ ENNReal.ofReal M := by
    refine essSup_le_of_ae_le _ (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => ?_)
    change (ENNReal.ofReal ((r - a) ^ k) * heatRowSliceSq b x v r) ^ (1 / 2 : ℝ) ≤ _
    rw [terminalRow_slice_eq hv (Ioo_subset_Icc_self hr) hr.2,
      ← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hr.1.le) _)]
    change ENNReal.ofReal (e r) ^ (1 / 2 : ℝ) ≤ _
    rw [← terminalRow_ofReal_sqrt (hE₀ r hr)]
    exact ENNReal.ofReal_le_ofReal (hE r hr)
  have hSum (r : ℝ) (hr : r ∈ Ioo a b) :
      ENNReal.ofReal ((r - a) ^ k) * ∑ j : Fin 2,
        heatRowSliceSq b x (fun s => covD act (B s) j (v s)) r = ENNReal.ofReal (d r) := by
    let A (j : Fin 2) (y : Torus2) := K r y * ‖covD act (B r) j (v r) y‖ ^ 2
    have hKc : Continuous (K r) := continuous_of_continuous_comp_torusProj
      ((contDiff_torusLift_slice (f := K) (terminalRow_pullback hr.2 a x)
        (right_mem_Icc.mpr hr.1.le)).continuous)
    have hAc (j : Fin 2) : Continuous (A j) := hKc.mul
      (((hD j).comp (continuous_const (y := (⟨r, Ioo_subset_Icc_self hr⟩ : Icc a b)) |>.prodMk
        continuous_id)).norm.pow 2)
    have hInt : (∫ y, ∑ j, A j y) = ∫ y,
        K r y * ∑ j : Fin 2, ‖covD act (B r) j (v r) y‖ ^ 2 := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => (Finset.mul_sum _ _ _).symm
    have hEq (j : Fin 2) := terminalRow_slice_eq (v := fun s => covD act (B s) j (v s))
      (hD j) (Ioo_subset_Icc_self hr) hr.2 x
    simp_rw [hEq]
    change ENNReal.ofReal ((r - a) ^ k) * ∑ j, ENNReal.ofReal (∫ y, A j y) = _
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => integral_nonneg
      (fun y => mul_nonneg (hK r hr y) (sq_nonneg _))),
      ← integral_finsetSum _ (fun j _ => (hAc j).integrable_of_hasCompactSupport
        (.of_compactSpace _)), hInt, ← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hr.1.le) _)]
  have hd : (∫⁻ r in Ioo a b, ENNReal.ofReal (d r)) ≤ ENNReal.ofReal (M ^ 2) := by
    apply terminalRow_lintegral_le_of_cutoff hab
    intro c hc
    have hDc (j : Fin 2) : Continuous (fun p : Icc a c × Torus2 =>
        covD act (B p.1) j (v p.1) p.2) := (hD j).comp
      ((continuous_inclusion (Icc_subset_Icc_right hc.2.le)).prodMap continuous_id)
    have hKc := continuous_torusLift_slab (f := K) (terminalRow_pullback hc.2 a x).continuousOn
    have hdc : ContinuousOn d (Icc a c) := ((continuousOn_id.sub continuousOn_const).pow k).mul
      (terminalRow_integral_continuousOn (hKc.mul
        (continuous_finsetSum _ (fun j _ => (hDc j).norm.pow 2))))
    have hi : IntegrableOn d (Ioo a c) volume :=
      hdc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr =>
        hD₀ r ⟨hr.1, hr.2.trans hc.2⟩), ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hc.1.le]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.mp (hI c hc)).2
  refine ⟨?_, ?_⟩
  · rw [setLIntegral_congr_fun measurableSet_Ioo hSum, two_mul, ENNReal.ofReal_add hM hM]
    apply add_le_add hSup
    exact (ENNReal.rpow_le_rpow hd (by norm_num)).trans_eq
      ((terminalRow_ofReal_sqrt (sq_nonneg M)).symm.trans (congrArg _ (Real.sqrt_sq hM)))
  · have hl : Tendsto e (𝓝[<] b) (𝓝 ((b - a) ^ k * ‖v b x‖ ^ 2)) :=
      ((((continuous_id.sub continuous_const).pow k).continuousAt :
        ContinuousAt (fun r : ℝ => (r - a) ^ k) b).continuousWithinAt.tendsto).mul
          (tendsto_flatHeatRow_sqNorm_moving_slice_internal hab hv x)
    have hb : Real.sqrt ((b - a) ^ k * ‖v b x‖ ^ 2) ≤ M :=
      le_of_tendsto ((Real.continuous_sqrt.tendsto _).comp hl)
        (Filter.Eventually.mono (Ioo_mem_nhdsLT hab) fun r hr => hE r hr)
    rw [Real.sqrt_mul (pow_nonneg (sub_nonneg.mpr hab.le) _), Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (sub_nonneg.mpr hab.le),
      ← div_eq_mul_one_div] at hb
    exact ENNReal.ofReal_le_ofReal hb

/-- Internal order-zero scalar estimate. The heat row has mass one on each cutoff slab,
and the moving row recovers the terminal pointwise bound. -/
theorem terminal_flatHeatRow_forced_zeroOrder_le_internal
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔤} {u G : ℝ → Torus2 → E}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => G q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hu : IsClassicalSolOn (fun r f y => covLap act (B r) f y + G r y) (Icc a b) u)
    (hu0 : u a = 0) :
    terminalForcedWordEstimate act B u G a b (ENNReal.ofReal 4) 0 := by
  let N := terminalForcingNorm act B G a b 0
  by_cases hN : N = ⊤
  · intro x
    change _ ≤ ENNReal.ofReal 4 * N ∧ _ ≤ ENNReal.ofReal 4 * N
    rw [hN, ENNReal.mul_top (by norm_num)]
    exact ⟨le_top, le_top⟩
  have hN₀ : N = ∫⁻ r in Ioo a b, ⨆ y, ENNReal.ofReal ‖G r y‖ := by
    simp [N, terminalForcingNorm, covariantDerivativeWord]
  have huc := continuous_torusLift_slab (f := u) hu.1.continuousOn
  have hDc (j : Fin 2) := continuous_torusLift_slab (f := fun r => covD act (B r) j (u r))
    (contDiffOn_covD_torusLift act hab (m := (⊤ : ℕ∞)) hB (by simpa using hu.1) j).continuousOn
  let g : C(Icc a b × Torus2, E) := ⟨_, continuous_torusLift_slab (f := G) hG.continuousOn⟩
  let gMax (r : ℝ) := ‖g.curry (projIcc a b hab.le r)‖
  have hgMax : Continuous gMax := (g.curry.continuous.comp continuous_projIcc).norm
  have hgr (r : ℝ) (hr : r ∈ Icc a b) :
      gMax r = ⨆ y : Torus2, ‖G r y‖ := by
    dsimp only [gMax]
    rw [projIcc_of_mem hab.le hr, ContinuousMap.norm_eq_iSup_norm]
    rfl
  have hgLe (r : ℝ) (hr : r ∈ Icc a b) (y : Torus2) : ‖G r y‖ ≤ gMax r := by
    dsimp only [gMax]
    rw [projIcc_of_mem hab.le hr]
    exact ContinuousMap.norm_coe_le_norm (g.curry ⟨r, hr⟩) y
  intro x
  let K (r : ℝ) (y : Torus2) := torusHeatKernel (b - r) (x - y)
  let e (r : ℝ) := ∫ y, K r y * ‖u r y‖ ^ 2
  let d (r : ℝ) := ∫ y, K r y * ∑ j : Fin 2, ‖covD act (B r) j (u r) y‖ ^ 2
  let p (r : ℝ) := ∫ y, K r y * inner ℝ (G r y) (u r y)
  have hKn (r : ℝ) (hr : r < b) (y : Torus2) : 0 ≤ K r y :=
    (torusHeatKernel_pos (sub_pos.mpr hr) _).le
  have hen (r : ℝ) (hr : r < b) : 0 ≤ e r :=
    integral_nonneg fun y => mul_nonneg (hKn r hr y) (sq_nonneg _)
  have hdn (r : ℝ) (hr : r < b) : 0 ≤ d r :=
    integral_nonneg fun y => mul_nonneg (hKn r hr y) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hcut (c : ℝ) (hc : c ∈ Ioo a b) :
      Real.sqrt (e c) ≤ 2 * N.toReal ∧ Real.sqrt (∫ r in a..c, d r) ≤ 2 * N.toReal := by
    have hK := terminalRow_pullback hc.2 a x
    have hKc := continuous_torusLift_slab (f := K) hK.continuousOn
    have hinc : Continuous (fun p : Icc a c × Torus2 =>
        (Set.inclusion (Icc_subset_Icc_right hc.2.le) p.1, p.2) : _ → Icc a b × Torus2) :=
      (continuous_inclusion _).prodMap continuous_id
    have hec : ContinuousOn e (Icc a c) :=
      terminalRow_integral_continuousOn (hKc.mul ((huc.comp hinc).norm.pow 2))
    have hpc : ContinuousOn p (Icc a c) :=
      terminalRow_integral_continuousOn (hKc.mul ((g.continuous.comp hinc).inner (huc.comp hinc)))
    obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn
      ⟨a, left_mem_Icc.mpr hc.1.le⟩ hec
    let M := Real.sqrt (e m)
    have hM : 0 ≤ M := Real.sqrt_nonneg _
    have hmSq : M ^ 2 = e m := Real.sq_sqrt (hen m (hm.2.trans_lt hc.2))
    have hnI (t : ℝ) (ht : t ∈ Icc a c) :
        (∫ r in a..t, gMax r) ≤ N.toReal := by
      refine (ENNReal.ofReal_le_iff_le_toReal hN).mp ?_
      rw [hN₀]
      refine (ofReal_intervalIntegral_le_lintegral ht.1 (fun _ _ => norm_nonneg _)).trans ?_
      refine (setLIntegral_mono' (g := fun r => ⨆ y, ENNReal.ofReal ‖G r y‖)
        measurableSet_Icc (fun r hr => ?_)).trans ?_
      · change ENNReal.ofReal (gMax r) ≤ ⨆ y, ENNReal.ofReal ‖G r y‖
        rw [hgr r ⟨hr.1, hr.2.trans (ht.2.trans hc.2.le)⟩]
        exact ofReal_iSup_le_iSup_ofReal _
      · rw [← restrict_Ioo_eq_restrict_Icc]
        exact lintegral_mono_set (Ioo_subset_Ioo_right (ht.2.trans hc.2.le))
    have hpoint (r : ℝ) (hr : r ∈ Icc a c) : p r ≤ M * gMax r := by
      have hrr : r ∈ Icc a b := ⟨hr.1, hr.2.trans hc.2.le⟩
      have hrl : r < b := hr.2.trans_lt hc.2
      have hrc : Continuous (fun y : Torus2 => (⟨r, hrr⟩, y) : _ → Icc a b × Torus2) :=
        continuous_const.prodMk continuous_id
      have hKsc := continuous_of_continuous_comp_torusProj
        ((contDiff_torusLift_slice (f := K) hK hr).continuous)
      have hGsc : Continuous (G r) := g.continuous.comp hrc
      have hm1 : (∫ y, K r y) = 1 := by
        dsimp only [K]
        rw [integral_sub_left_eq_self _ _ x, integral_torusHeatKernel (sub_pos.mpr hrl)]
      have hg2 : (∫ y, K r y * ‖G r y‖ ^ 2) ≤ gMax r ^ 2 := by
        calc
          _ ≤ ∫ y, K r y * gMax r ^ 2 := integral_mono
            ((hKsc.mul (hGsc.norm.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _))
            ((hKsc.mul continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _))
            (fun y => mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (hgLe r hrr y) _) (hKn r hrl y))
          _ = _ := by rw [integral_mul_const, hm1, one_mul]
      have husc : Continuous (u r) := huc.comp hrc
      refine (terminalRow_integral_inner_le hKsc (hKn r hrl) husc hGsc).trans ?_
      have hs := (Real.sqrt_le_sqrt hg2).trans_eq (Real.sqrt_sq (norm_nonneg _))
      change Real.sqrt (∫ y, K r y * ‖G r y‖ ^ 2) * Real.sqrt (e r) ≤ M * gMax r
      simpa only [mul_comm M] using
        mul_le_mul hs (Real.sqrt_le_sqrt (hmax hr)) (Real.sqrt_nonneg _) (norm_nonneg _)
    have hbal (t : ℝ) (ht : t ∈ Icc a c) :
        (1 / 2 : ℝ) * e t + (∫ r in a..t, d r) ≤ M * N.toReal := by
      rcases eq_or_lt_of_le ht.1 with rfl | hat
      · simp [e, hu0, hM, ENNReal.toReal_nonneg, mul_nonneg]
      have hsubt : Icc a t ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Icc a b ×ˢ univ :=
        Set.prod_mono (Icc_subset_Icc_right (ht.2.trans hc.2.le)) subset_rfl
      have hut : IsClassicalSolOn
          (fun r f y => covLap act (B r) f y + G r y +
            ∑ j : Fin 2, covD act (B r) j (fun _ => 0) y) (Icc a t) u := by
        refine ⟨hu.1.mono hsubt, fun r hr y => ?_⟩
        rw [interior_Icc] at hr
        simpa [covD, torusPartial] using hu.2 r
          (by rw [interior_Icc]; exact ⟨hr.1, hr.2.trans_le (ht.2.trans hc.2.le)⟩) y
      have h := weightedBackwardCaloric_divergence_energy_identity act hskew
        (a := a - 1) (l := a) (c := t) (α := 0) (by linarith) hat
        ((hB.of_le (by simp)).mono hsubt) (hG.continuousOn.mono hsubt)
        (fun _ => contDiffOn_const) ((terminalRow_pullback (ht.2.trans_lt hc.2) a x).of_le
          (by simp)) (fun r hr y => terminalRow_hasDerivAt (hr.2.trans_le (ht.2.trans hc.2.le))
            x y) hut
      have hEq : (1 / 2 : ℝ) * e t + (∫ r in a..t, d r) = ∫ r in a..t, p r := by
        simpa [e, d, p, K, hu0, Real.rpow_zero] using h
      rw [hEq]
      have hmono := intervalIntegral.integral_mono_on ht.1
        ((hpc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
        ((hgMax.const_mul M).intervalIntegrable (μ := volume) a t)
        (fun r hr => hpoint r ⟨hr.1, hr.2.trans ht.2⟩)
      rw [intervalIntegral.integral_const_mul] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_left (hnI t ht) hM)
    have hnonneg (t : ℝ) (ht : t ∈ Icc a c) : 0 ≤ ∫ r in a..t, d r :=
      intervalIntegral.integral_nonneg ht.1 (fun r hr => hdn r (hr.2.trans_lt
        (ht.2.trans_lt hc.2)))
    have hMbound : M ≤ 2 * N.toReal := by
      have hh := hbal m hm
      rw [← hmSq] at hh
      by_contra! hbad
      have hp : 0 < M := lt_of_le_of_lt (by positivity) hbad
      nlinarith [mul_pos hp (sub_pos.mpr hbad), hnonneg m hm]
    have hdBound : Real.sqrt (∫ r in a..c, d r) ≤ 2 * N.toReal := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      have hmc := mul_le_mul_of_nonneg_right hMbound (ENNReal.toReal_nonneg (a := N))
      nlinarith [hbal c (right_mem_Icc.mpr hc.1.le), hen c hc.2]
    exact ⟨(Real.sqrt_le_sqrt (hmax (right_mem_Icc.mpr hc.1.le))).trans hMbound, hdBound⟩
  have hbnd := terminalRow_word_bounds act hab x 0 huc hDc
    (show 0 ≤ 2 * N.toReal by positivity)
    (fun c hc => by simpa only [pow_zero, one_mul, e, K] using (hcut c hc).1)
    (fun c hc => by simpa only [pow_zero, one_mul, d, K] using (hcut c hc).2)
  have hR : ENNReal.ofReal (2 * (2 * N.toReal)) = ENNReal.ofReal 4 * N := by
    rw [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num,
      ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ)),
      ENNReal.ofReal_toReal hN]
  change _ ≤ ENNReal.ofReal 4 * N ∧ _ ≤ ENNReal.ofReal 4 * N
  rw [← hR]
  refine ⟨?_, ?_⟩
  · simpa only [heatRowWordEnergy, covariantDerivativeWords, covariantDerivativeWord,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using hbnd.1
  · have hmono : 2 * N.toReal ≤ 2 * (2 * N.toReal) := by
      linarith [ENNReal.toReal_nonneg (a := N)]
    simpa [covariantDerivativeWords, covariantDerivativeWord] using
      hbnd.2.trans (ENNReal.ofReal_le_ofReal hmono)

/-- Internal closed-slab form of the forced scalar word evolution. -/
theorem hasDerivAt_covariantDerivativeWord_forced_Icc_internal (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    {a b : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} {u G : ℝ → Torus2 → E}
    (hB : IsYMFlowOn S (Icc a b) B)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => G q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hu : IsClassicalSolOn (fun r f y => covLap act (B r) f y + G r y) (Icc a b) u)
    {r : ℝ} (hr : r ∈ Ioo a b) (w : List (Fin 2)) (x : Torus2) :
    HasDerivAt (fun t => covariantDerivativeWord act (B t) (u t) w x)
      (covLap act (B r) (covariantDerivativeWord act (B r) (u r) w) x +
        (scalarHeatWordForcing S act (B r) (u r) w x +
          covariantDerivativeWord act (B r) (G r) w x)) r := by
  let B' (t : ℝ) := B (t + a)
  let u' (t : ℝ) := u (t + a)
  let G' (t : ℝ) := G (t + a)
  let T := b - a
  let l := (r - a) / 2
  have hl : 0 < l := by dsimp [l]; linarith [hr.1]
  have hrT : r - a ∈ Ioo l T := by
    exact ⟨by dsimp [l]; linarith [hr.1], sub_lt_sub_right hr.2 _⟩
  let shift (q : ℝ × (Fin 2 → ℝ)) : ℝ × (Fin 2 → ℝ) := (q.1 + a, q.2)
  have hshift : ContDiff ℝ (⊤ : ℕ∞) shift :=
    (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  have hmem (q : ℝ × (Fin 2 → ℝ)) (hq : q.1 ∈ Ioc 0 T) :
      shift q ∈ Icc a b ×ˢ (univ : Set (Fin 2 → ℝ)) :=
    ⟨⟨by dsimp [shift]; linarith [hq.1], by dsimp [shift]; linarith [hq.2]⟩, mem_univ _⟩
  have hmaps : MapsTo shift (Icc l T ×ˢ univ) (Icc a b ×ˢ univ) :=
    fun q hq => hmem q ⟨hl.trans_le hq.1.1, hq.1.2⟩
  have hB' : IsYMFlowOn S (Ioc 0 T) B' := by
    refine ⟨hB.1.comp hshift.contDiffOn (fun q hq => hmem q hq.1), fun t ht y => ?_⟩
    rw [interior_Ioc] at ht
    have ht' : t + a ∈ interior (Icc a b) := by
      rw [interior_Icc]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact (hB.2 (t + a) ht' y).comp_add_const t a
  have hdu (y : Torus2) :
      HasDerivAt (fun t => u' t y)
        (covLap act (B' (r - a)) (u' (r - a)) y + G' (r - a) y) (r - a) := by
    have hd : HasDerivAt (fun t => u t y) (covLap act (B r) (u r) y + G r y) (r - a + a) := by
      rw [sub_add_cancel]
      exact hu.2 r (by rwa [interior_Icc]) y
    simpa only [sub_add_cancel, B', u', G'] using hd.comp_add_const (r - a) a
  have hd := hasDerivAt_covariantDerivativeWord_forced_evolution_of_isYMFlowOn
    S act hact hl (hrT.1.trans hrT.2) le_rfl hB'
    (u := u') (G := G') (hu.1.comp hshift.contDiffOn hmaps)
    (hG.comp hshift.contDiffOn hmaps) hrT hdu w x
  simpa only [B', u', G', sub_add_cancel] using hd.comp_sub_const r a

omit [FiniteDimensional ℝ E] in
/-- Internal bound for the weight derivative in the forcing flux. The Fisher estimate
supplies the factor `(b - r)⁻¹ᐟ²` for the single derivative moved onto the row. -/
theorem neg_integral_torusHeatRow_partial_inner_le_internal
    {τ : ℝ} (hτ : 0 < τ) (x : Torus2) (j : Fin 2)
    {v H : Torus2 → E} (hv : Continuous v) (hH : Continuous H)
    {g : ℝ} (hg : 0 ≤ g) (hHg : ∀ y, ‖H y‖ ≤ g) :
    let K := fun y => torusHeatKernel τ (x - y)
    (-(∫ y, torusPartial j K y * inner ℝ (H y) (v y)) ≤
      Real.sqrt (1 / τ) * g * Real.sqrt (∫ y, K y * ‖v y‖ ^ 2)) := by
  let K := fun y => torusHeatKernel τ (x - y)
  have hKn (y : Torus2) : 0 < K y := torusHeatKernel_pos hτ _
  have hKs : ContDiff ℝ 1 (K ∘ torusProj) := by
    have h := terminalRow_pullback (b := τ) (c := 0) hτ 0 x
    simpa only [sub_zero, Function.comp_def] using
      (contDiff_torusLift_slice (f := fun s y => torusHeatKernel (τ - s) (x - y))
        (h.of_le (by simp)) (right_mem_Icc.mpr le_rfl))
  have hKc := continuous_of_continuous_comp_torusProj hKs.continuous
  have hKp := continuous_torusPartial hKs j
  let p (y : Torus2) := |torusPartial j K y| / Real.sqrt (K y)
  let q (y : Torus2) := Real.sqrt (K y) * ‖v y‖
  have hp : Continuous p := hKp.abs.div (Real.continuous_sqrt.comp hKc)
    (fun y => (Real.sqrt_pos.mpr (hKn y)).ne')
  have hq : Continuous q := (Real.continuous_sqrt.comp hKc).mul hv.norm
  have hp_eq (y : Torus2) : p y ^ 2 = torusPartial j K y ^ 2 / K y := by
    dsimp only [p]
    rw [div_pow, sq_abs, Real.sq_sqrt (hKn y).le]
  have hq_eq (y : Torus2) : q y ^ 2 = K y * ‖v y‖ ^ 2 := by
    dsimp only [q]
    rw [mul_pow, Real.sq_sqrt (hKn y).le]
  have hp_bound : (∫ y, p y ^ 2) ≤ 1 / τ := by
    simp_rw [hp_eq]
    exact (integral_sq_torusPartial_torusHeatKernel_row_div_le hτ x j).trans
      (by gcongr; linarith)
  have hCS := terminalRow_sqrt_integral_le
    (terminalRow_memLp_two (μ := volume) hp) (terminalRow_memLp_two hq)
    (ae_of_all _ fun y => div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
    (ae_of_all _ fun y => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  simp_rw [hq_eq] at hCS
  change -(∫ y, torusPartial j K y * inner ℝ (H y) (v y)) ≤ _
  rw [← integral_neg]
  calc
    _ ≤ ∫ y, g * (p y * q y) := integral_mono
      ((hKp.mul (hH.inner hv)).neg.integrable_of_hasCompactSupport (.of_compactSpace _))
      (((hp.mul hq).const_mul g).integrable_of_hasCompactSupport (.of_compactSpace _))
      (fun y => by
        have hs : Real.sqrt (K y) ≠ 0 := (Real.sqrt_pos.mpr (hKn y)).ne'
        have hEq : p y * q y = |torusPartial j K y| * ‖v y‖ := by
          dsimp only [p, q]
          field_simp
        rw [hEq]
        calc
          _ ≤ |torusPartial j K y * inner ℝ (H y) (v y)| := neg_le_abs _
          _ ≤ |torusPartial j K y| * (g * ‖v y‖) := by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right (hHg y) (norm_nonneg _))) (abs_nonneg _)
          _ = _ := by ring)
    _ ≤ g * (Real.sqrt (1 / τ) * Real.sqrt (∫ y, K y * ‖v y‖ ^ 2)) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hCS.trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hp_bound) (Real.sqrt_nonneg _))) hg
    _ = _ := by ring

omit [FiniteDimensional ℝ E] in
/-- Internal bound on the two terms of a single forcing flux. Young's inequality
absorbs half the corresponding directional dissipation. -/
theorem neg_integral_torusHeatRow_flux_le_internal
    {τ : ℝ} (hτ : 0 < τ) (x : Torus2) (j : Fin 2)
    {v H D : Torus2 → E} (hv : Continuous v) (hH : Continuous H) (hD : Continuous D)
    {g : ℝ} (hg : 0 ≤ g) (hHg : ∀ y, ‖H y‖ ≤ g) :
    let K := fun y => torusHeatKernel τ (x - y)
    (-(∫ y, K y * inner ℝ (H y) (D y) + torusPartial j K y * inner ℝ (H y) (v y)) ≤
      (g ^ 2 + (∫ y, K y * ‖D y‖ ^ 2)) / 2 +
        Real.sqrt (1 / τ) * g * Real.sqrt (∫ y, K y * ‖v y‖ ^ 2)) := by
  let K := fun y => torusHeatKernel τ (x - y)
  have hKs : ContDiff ℝ 1 (K ∘ torusProj) := by
    have h := terminalRow_pullback (b := τ) (c := 0) hτ 0 x
    simpa only [sub_zero, Function.comp_def] using
      (contDiff_torusLift_slice (f := fun s y => torusHeatKernel (τ - s) (x - y))
        (h.of_le (by simp)) (right_mem_Icc.mpr le_rfl))
  have hKc := continuous_of_continuous_comp_torusProj hKs.continuous
  have hKn (y : Torus2) : 0 ≤ K y := (torusHeatKernel_pos hτ _).le
  let p (y : Torus2) := K y * inner ℝ (H y) (D y)
  let q (y : Torus2) := torusPartial j K y * inner ℝ (H y) (v y)
  have hp : Continuous p := hKc.mul (hH.inner hD)
  have hq : Continuous q := (continuous_torusPartial hKs j).mul (hH.inner hv)
  have hd (y : Torus2) : -p y ≤ K y * (g ^ 2 / 2 + ‖D y‖ ^ 2 / 2) := by
    dsimp only [p]
    rw [← mul_neg]
    apply mul_le_mul_of_nonneg_left _ (hKn y)
    have h := (neg_le_abs _).trans ((abs_real_inner_le_norm (H y) (D y)).trans
      (mul_le_mul_of_nonneg_right (hHg y) (norm_nonneg _)))
    nlinarith [sq_nonneg (g - ‖D y‖)]
  have hhalf : -(∫ y, p y) ≤ (g ^ 2 + (∫ y, K y * ‖D y‖ ^ 2)) / 2 := by
    have hi : ∫ y, K y = 1 := by
      dsimp only [K]
      rw [integral_sub_left_eq_self _ _ x, integral_torusHeatKernel hτ]
    rw [← integral_neg]
    refine (integral_mono (hp.neg.integrable_of_hasCompactSupport (.of_compactSpace _))
      ((hKc.mul (continuous_const.add ((hD.norm.pow 2).div_const 2)))
        |>.integrable_of_hasCompactSupport (.of_compactSpace _)) hd).trans_eq ?_
    change (∫ y, K y * (g ^ 2 / 2 + ‖D y‖ ^ 2 / 2)) = _
    have hEq : (fun y => K y * (g ^ 2 / 2 + ‖D y‖ ^ 2 / 2)) =
        fun y => K y * (g ^ 2 / 2) + (K y * ‖D y‖ ^ 2) / 2 := by
      funext y
      ring
    have hi₁ : Integrable (fun y => K y * (g ^ 2 / 2)) volume :=
      (hKc.mul continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hi₂ : Integrable (fun y => (K y * ‖D y‖ ^ 2) / 2) volume :=
      ((hKc.mul (hD.norm.pow 2)).div_const 2).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [hEq, integral_add hi₁ hi₂, integral_mul_const, hi, one_mul, integral_div, add_div]
  change -(∫ y, p y + q y) ≤ _
  rw [integral_add (hp.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hq.integrable_of_hasCompactSupport (.of_compactSpace _)), neg_add]
  exact add_le_add hhalf (neg_integral_torusHeatRow_partial_inner_le_internal hτ x j hv hH hg hHg)

/-- Internal positive-order energy identity on a terminal-row cutoff slab.
The initial term vanishes with the integer time weight. -/
theorem terminal_flatHeatRow_weighted_divergence_identity_internal
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a c b : ℝ} (hac : a < c) (hcb : c < b) (x : Torus2) (k : ℕ)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {v R : ℝ → Torus2 → E}
    {H : Fin 2 → ℝ → Torus2 → E}
    (hB : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc a c ×ˢ univ))
    (hR : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => R q.1 (torusProj q.2))
      (Icc a c ×ˢ univ))
    (hH : ∀ j, ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => H j q.1 (torusProj q.2))
      (Icc a c ×ˢ univ))
    (hv : IsClassicalSolOn (fun r f y =>
      covLap act (B r) f y + R r y + ∑ j, covD act (B r) j (H j r) y) (Icc a c) v) :
    let K := fun r y => torusHeatKernel (b - r) (x - y)
    let Q := fun r => ∫ y, K r y * ‖v r y‖ ^ 2
    let D := fun r => ∫ y, K r y * ∑ j : Fin 2, ‖covD act (B r) j (v r) y‖ ^ 2
    let A := fun r => ∫ y, K r y * inner ℝ (R r y) (v r y)
    let I := fun r => ∫ y, ∑ j : Fin 2,
      (K r y * inner ℝ (H j r y) (covD act (B r) j (v r) y) +
        torusPartial j (K r) y * inner ℝ (H j r y) (v r y))
    (c - a) ^ (k + 1) * ((1 / 2 : ℝ) * Q c) + (∫ r in a..c, (r - a) ^ (k + 1) * D r) =
      ∫ r in a..c, (k + 1 : ℝ) * (r - a) ^ k * ((1 / 2 : ℝ) * Q r) +
        (r - a) ^ (k + 1) * (A r - I r) := by
  dsimp only
  let K (r : ℝ) (y : Torus2) := torusHeatKernel (b - r) (x - y)
  let Q (r : ℝ) := ∫ y, K r y * ‖v r y‖ ^ 2
  let D (r : ℝ) := ∫ y, K r y * ∑ j : Fin 2, ‖covD act (B r) j (v r) y‖ ^ 2
  let A (r : ℝ) := ∫ y, K r y * inner ℝ (R r y) (v r y)
  let I (r : ℝ) := ∫ y, ∑ j : Fin 2,
    (K r y * inner ℝ (H j r y) (covD act (B r) j (v r) y) +
      torusPartial j (K r) y * inner ℝ (H j r y) (v r y))
  let W (r : ℝ) := (r - a) ^ (k + 1)
  let U (r : ℝ) := (k + 1 : ℝ) * (r - a) ^ k * ((1 / 2 : ℝ) * Q r) +
    W r * (A r - I r)
  let L (l : ℝ) := W c * ((1 / 2 : ℝ) * Q c) + ∫ r in l..c, W r * D r
  let P (l : ℝ) := W l * ((1 / 2 : ℝ) * Q l) + ∫ r in l..c, U r
  have hK := terminalRow_pullback hcb a x
  have hKc := continuous_torusLift_slab (f := K) hK.continuousOn
  have hvc := continuous_torusLift_slab (f := v) hv.1.continuousOn
  have hDc (j : Fin 2) := continuous_torusLift_slab (f := fun r => covD act (B r) j (v r))
    (contDiffOn_covD_torusLift act hac (m := 1) hB (hv.1.of_le (by simp)) j).continuousOn
  have hHc (j : Fin 2) := continuous_torusLift_slab (f := H j) (hH j).continuousOn
  have hKpc (j : Fin 2) := continuous_torusLift_slab (f := fun r => torusPartial j (K r))
    (contDiffOn_torusPartial_lift (f := K) hac (m := 1) (hK.of_le (by simp)) j).continuousOn
  have hQc : ContinuousOn Q (Icc a c) :=
    terminalRow_integral_continuousOn (hKc.mul (hvc.norm.pow 2))
  have hDc' : ContinuousOn D (Icc a c) := terminalRow_integral_continuousOn
    (hKc.mul (continuous_finsetSum _ fun j _ => (hDc j).norm.pow 2))
  have hAc : ContinuousOn A (Icc a c) := terminalRow_integral_continuousOn
    (hKc.mul ((continuous_torusLift_slab (f := R) hR).inner hvc))
  have hIc : ContinuousOn I (Icc a c) := terminalRow_integral_continuousOn
    (continuous_finsetSum _ (fun j _ =>
      (hKc.mul ((hHc j).inner (hDc j))).add ((hKpc j).mul ((hHc j).inner hvc))))
  have hW : Continuous W := (continuous_id.sub continuous_const).pow _
  have hw' : Continuous (fun r : ℝ => (k + 1 : ℝ) * (r - a) ^ k) :=
    ((continuous_id.sub continuous_const).pow k).const_mul _
  have hU : ContinuousOn U (Icc a c) := by
    exact (hw'.continuousOn.mul (hQc.const_mul (1 / 2))).add (hW.continuousOn.mul (hAc.sub hIc))
  have hprimitive {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a c)) :
      ContinuousOn (fun l => ∫ r in l..c, f r) (Icc a c) := by
    have hi : IntegrableOn f (uIcc a c) volume := by
      rw [uIcc_of_le hac.le]
      exact hf.integrableOn_Icc
    simpa only [uIcc_of_le hac.le] using intervalIntegral.continuousOn_primitive_interval_left hi
  have hL : ContinuousOn L (Icc a c) :=
    continuousOn_const.add (hprimitive (hW.continuousOn.mul hDc'))
  have hP : ContinuousOn P (Icc a c) :=
    (hW.continuousOn.mul (hQc.const_mul (1 / 2))).add (hprimitive hU)
  have heq (l : ℝ) (hl : l ∈ Ioo a c) : L l = P l := by
    have hs : Icc l c ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Icc a c ×ˢ univ :=
      Set.prod_mono (Icc_subset_Icc_left hl.1.le) subset_rfl
    have hvs : IsClassicalSolOn (fun r f y =>
        covLap act (B r) f y + R r y + ∑ j, covD act (B r) j (H j r) y) (Icc l c) v := by
      refine ⟨hv.1.mono hs, fun r hr y => hv.2 r ?_ y⟩
      rw [interior_Icc] at hr ⊢
      exact ⟨hl.1.trans hr.1, hr.2⟩
    have h := weightedBackwardCaloric_divergence_energy_identity act hskew
      (α := (↑(k + 1) : ℝ)) hl.1 hl.2 (hB.mono hs) (hR.mono hs)
      (fun j => (hH j).mono hs) ((hK.of_le (by simp)).mono hs)
      (fun r hr y => terminalRow_hasDerivAt (hr.2.trans hcb) x y) hvs
    have hk : (↑(k + 1) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
    simp only [hk, Real.rpow_natCast] at h
    simpa only [L, P, W, U, Nat.cast_add, Nat.cast_one, K, Q, D, A, I] using h
  have hsub : 𝓝[>] a ≤ 𝓝[Icc a c] a :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (mem_of_superset (Ioo_mem_nhdsGT hac) Ioo_subset_Icc_self))
  have hd : L a = P a := tendsto_nhds_unique_of_eventuallyEq
    ((hL a (left_mem_Icc.mpr hac.le)).tendsto.mono_left hsub)
    ((hP a (left_mem_Icc.mpr hac.le)).tendsto.mono_left hsub)
    (Filter.Eventually.mono (Ioo_mem_nhdsGT hac) heq)
  simpa only [L, P, U, W, sub_self, zero_pow (Nat.succ_ne_zero _), zero_mul, zero_add] using hd

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
/-- Internal forcing controls for a single word. Take the cutoff before the pole when
using the singular time weight, and recover the budget from the `d = b` term of `N_k`. -/
theorem exists_terminalForcingNorm_word_profile_internal
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {a b : ℝ} (hab : a < b)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {G : ℝ → Torus2 → E}
    {k j : ℕ} (hjk : j < k) {w : List (Fin 2)} (hw : w ∈ covariantDerivativeWords j)
    (hG : Continuous (fun p : Icc a b × Torus2 =>
      covariantDerivativeWord act (B p.1) (G p.1) w p.2)) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ r, 0 ≤ f r) ∧
      (∀ r ∈ Icc a b, ∀ y, Real.sqrt (r - a) ^ (j + 1) *
        ‖covariantDerivativeWord act (B r) (G r) w y‖ ≤ f r) ∧
      ∀ c ∈ Ioo a b,
        ENNReal.ofReal (Real.sqrt (∫ r in a..c, f r ^ 2)) ≤
          terminalForcingNorm act B G a b k ∧
        ENNReal.ofReal (∫ r in a..c, Real.sqrt (1 / (b - r)) * f r) ≤
          terminalForcingNorm act B G a b k := by
  let g : C(Icc a b × Torus2, E) := ⟨_, hG⟩
  let f (r : ℝ) := Real.sqrt (r - a) ^ (j + 1) * ‖g.curry (projIcc a b hab.le r)‖
  have hf : Continuous f :=
    ((Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).pow _).mul
      (g.curry.continuous.comp continuous_projIcc).norm
  have hn (r : ℝ) : 0 ≤ f r := by dsimp [f]; positivity
  refine ⟨f, hf, hn, fun r hr y => ?_, ?_⟩
  · dsimp only [f]
    rw [projIcc_of_mem hab.le hr]
    exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (g.curry ⟨r, hr⟩) y)
      (pow_nonneg (Real.sqrt_nonneg _) _)
  let P (l : ℕ) (v : List (Fin 2)) (r : ℝ) :=
    ENNReal.ofReal ((r - a) ^ (((l : ℝ) + 1) / 2)) *
      ⨆ y : Torus2, ENNReal.ofReal ‖covariantDerivativeWord act (B r) (G r) v y‖
  let L (l : ℕ) (v : List (Fin 2)) :=
    (∫⁻ r in Ioo a b, (P l v r) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
  let J (l : ℕ) (v : List (Fin 2)) :=
    ⨆ d : Ioc a b, ∫⁻ r in Ioo a (d : ℝ),
      ENNReal.ofReal (((d : ℝ) - r) ^ (-(1 / 2 : ℝ))) * P l v r
  have hN : L j w + J j w ≤ terminalForcingNorm act B G a b k := by
    calc
      L j w + J j w ≤ ((covariantDerivativeWords j).map fun v => L j v + J j v).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem (f := fun v => L j v + J j v) hw)
      _ ≤ ∑ l ∈ Finset.range k, ((covariantDerivativeWords l).map fun v => L l v + J l v).sum :=
        Finset.single_le_sum (f := fun l =>
          ((covariantDerivativeWords l).map fun v => L l v + J l v).sum)
          (fun _ _ => zero_le) (Finset.mem_range.mpr hjk)
      _ ≤ terminalForcingNorm act B G a b k := by
        change _ ≤ (∫⁻ r in Ioo a b, ⨆ y, ENNReal.ofReal ‖G r y‖) +
          ∑ l ∈ Finset.range k, ((covariantDerivativeWords l).map fun v => L l v + J l v).sum
        exact le_add_self
  have hp (r : ℝ) (hr : r ∈ Icc a b) : ENNReal.ofReal (f r) ≤ P j w r := by
    dsimp only [f]
    rw [projIcc_of_mem hab.le hr, ContinuousMap.norm_eq_iSup_norm,
      ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg _) _)]
    have hpow : Real.sqrt (r - a) ^ (j + 1) = (r - a) ^ (((j : ℝ) + 1) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (sub_nonneg.mpr hr.1),
        Nat.cast_add, Nat.cast_one, one_div_mul_eq_div]
    rw [hpow]
    exact mul_le_mul_of_nonneg_left (ofReal_iSup_le_iSup_ofReal fun y =>
      ‖g.curry ⟨r, hr⟩ y‖) zero_le
  intro c hc
  have hsets : Ioo a c ⊆ Ioo a b := Ioo_subset_Ioo_right hc.2.le
  have hI (F : ℝ → ℝ) (hFn : ∀ r ∈ Ioc a c, 0 ≤ F r) :
      ENNReal.ofReal (∫ r in a..c, F r) ≤ ∫⁻ r in Ioo a c, ENNReal.ofReal (F r) := by
    rw [restrict_Ioo_eq_restrict_Icc]
    exact ofReal_intervalIntegral_le_lintegral hc.1.le hFn
  refine ⟨?_, ?_⟩
  · rw [terminalRow_ofReal_sqrt (intervalIntegral.integral_nonneg hc.1.le
      (fun _ _ => sq_nonneg _))]
    apply (ENNReal.rpow_le_rpow ?_ (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
      ((le_add_right le_rfl).trans hN)
    refine (hI (fun r => f r ^ 2) (fun _ _ => sq_nonneg _)).trans
      ((setLIntegral_mono' (g := fun r => P j w r ^ (2 : ℝ)) measurableSet_Ioo
        (fun r hr => ?_)).trans (lintegral_mono_set hsets))
    rw [ENNReal.ofReal_pow (hn r) 2, ← ENNReal.rpow_natCast (ENNReal.ofReal (f r)) 2]
    exact ENNReal.rpow_le_rpow (hp r ⟨hr.1.le, (hr.2.trans hc.2).le⟩) (by norm_num)
  · refine (hI (fun r => Real.sqrt (1 / (b - r)) * f r) (fun r _ =>
      mul_nonneg (Real.sqrt_nonneg _) (hn r))).trans ?_
    let W (r : ℝ) := ENNReal.ofReal ((b - r) ^ (-(1 / 2 : ℝ))) * P j w r
    refine (setLIntegral_mono' (g := W) measurableSet_Ioo (fun r hr => ?_)).trans
      ((lintegral_mono_set (f := W) hsets).trans ?_)
    · have hrb : 0 < b - r := sub_pos.mpr (hr.2.trans hc.2)
      have hq : Real.sqrt (1 / (b - r)) = (b - r) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.rpow_neg hrb.le,
          ← Real.sqrt_eq_rpow, one_div]
      rw [hq, ENNReal.ofReal_mul (Real.rpow_nonneg hrb.le _)]
      exact mul_le_mul_of_nonneg_left (hp r ⟨hr.1.le, (hr.2.trans hc.2).le⟩) zero_le
    · exact (le_iSup (fun d : Ioc a b => ∫⁻ r in Ioo a (d : ℝ),
        ENNReal.ofReal (((d : ℝ) - r) ^ (-(1 / 2 : ℝ))) * P j w r)
        ⟨b, hab, le_rfl⟩).trans (le_add_self.trans hN)

/-- Internal divergence form of the equation for a nonempty scalar word. The first
letter acts on the lower-order forcing in its own spatial component. -/
theorem isClassicalSolOn_covariantDerivativeWord_divergence_internal
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔤} {u G : ℝ → Torus2 → E}
    (hB : IsYMFlowOn S (Icc a b) B)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => G q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hu : IsClassicalSolOn (fun r f y => covLap act (B r) f y + G r y) (Icc a b) u)
    (i : Fin 2) (w : List (Fin 2)) :
    let v := fun r => covariantDerivativeWord act (B r) (u r) (i :: w)
    let R := fun r => scalarHeatWordForcing S act (B r) (u r) (i :: w)
    let H := fun j r => if j = i then covariantDerivativeWord act (B r) (G r) w else 0
    ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => R q.1 (torusProj q.2)) (Icc a b ×ˢ univ) ∧
      (∀ j, ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => H j q.1 (torusProj q.2))
        (Icc a b ×ˢ univ)) ∧
      IsClassicalSolOn (fun r f y =>
        covLap act (B r) f y + R r y + ∑ j, covD act (B r) j (H j r) y) (Icc a b) v := by
  let v := fun r => covariantDerivativeWord act (B r) (u r) (i :: w)
  let R := fun r => scalarHeatWordForcing S act (B r) (u r) (i :: w)
  let H := fun j r => if j = i then covariantDerivativeWord act (B r) (G r) w else 0
  change ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => R q.1 (torusProj q.2)) _ ∧
    (∀ j, ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => H j q.1 (torusProj q.2)) _) ∧
    IsClassicalSolOn (fun r f y =>
      covLap act (B r) f y + R r y + ∑ j, covD act (B r) j (H j r) y) (Icc a b) v
  refine ⟨?_, ?_, ⟨contDiffOn_covariantDerivativeWord act hab hB.1 hu.1 (i :: w), ?_⟩⟩
  · have hcurv (i j : Fin 2) := contDiffOn_curvature_torusLift S hab (m := (⊤ : ℕ∞))
      (by simpa using hB.1) i j
    have hterm (d : CovariantHeatContraction) :
        ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) =>
          d.evaluate S act (B q.1) (u q.1) (torusProj q.2)) (Icc a b ×ˢ univ) := by
      unfold CovariantHeatContraction.evaluate curvatureContraction
      refine ContinuousOn.const_smul ?_ _
      apply continuousOn_finsetSum _ (fun j _ => ?_)
      exact ((act.toContinuousBilinearMap.contDiff.comp_contDiffOn
        (contDiffOn_covariantDerivativeWord S.bracket hab hB.1
          (u := fun r y => curvature S (B r) y d.row j) (hcurv d.row j) d.curvatureWord)).clm_apply
          (contDiffOn_covariantDerivativeWord act hab hB.1 hu.1
            (d.sectionOuter ++ j :: d.sectionInner))).continuousOn
    change ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) =>
      ((scalarHeatCommutatorTerms (i :: w)).map
        (fun d => d.evaluate S act (B q.1) (u q.1) (torusProj q.2))).sum) _
    generalize scalarHeatCommutatorTerms (i :: w) = L
    induction L with
    | nil => exact continuousOn_const
    | cons d L ih => exact (hterm d).add ih
  · intro j
    by_cases h : j = i
    · simpa only [H, h, ite_true] using
        (contDiffOn_covariantDerivativeWord act hab hB.1 hG w).of_le
          (show (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
    · simpa only [H, h, ite_false, Pi.zero_apply] using
        (contDiffOn_const (c := (0 : E)) (n := 1))
  · intro r hr y
    have hsum : (∑ j, covD act (B r) j (H j r) y) =
        covariantDerivativeWord act (B r) (G r) (i :: w) y := by
      rw [Finset.sum_eq_single i]
      · simp only [H, ite_true, covariantDerivativeWord]
      · intro j _ hj
        simp [H, hj, covD, torusPartial]
      · simp
    rw [interior_Icc] at hr
    change HasDerivAt (fun t => v t y)
      (covLap act (B r) (v r) y + R r y + ∑ j, covD act (B r) j (H j r) y) r
    rw [hsum, add_assoc]
    exact hasDerivAt_covariantDerivativeWord_forced_Icc_internal S act hact hB hG hu hr
      (i :: w) y

end TerminalRow

end YangMillsGlobal.Proofs

end
