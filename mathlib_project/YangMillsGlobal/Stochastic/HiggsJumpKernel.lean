/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagation
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Heat.CurvaturePropagationKernelPairing
public import YangMillsGlobal.Stochastic.WindowFieldChaos

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.LocalAtTarget
import YangMillsGlobal.Gauge.FourierDensity
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CurvatureNormTransfers
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.RoughPropagation
import YangMillsGlobal.Heat.ScalarClosedSourceKernel
import YangMillsGlobal.Stochastic.JumpKernel
import YangMillsGlobal.Stochastic.RefinedFluctuations
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantDuhamel
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Higgs heat kernel across a jump

Internal helpers for #107 and the Section 10 cross-term estimate
(`Yang-Mills_Global.tex` L13159–13182).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal InnerProductSpace Interval NNReal Topology

namespace YangMillsGlobal

section Scalar

variable {𝔤 Y : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

-- The scalar trace argument uses the same private proof as CurvaturePropagationKernelPairing.
private theorem higgs_pairKernel_eq_sum_of_matrix_entries (u : TestDual Y) (K : Torus2 → Y →L[ℝ] Y)
    (φ : Fin (Module.finrank ℝ Y) → Fin (Module.finrank ℝ Y) → testFunctions)
    (hφ : ∀ i j, (φ i j : Torus2 → ℝ) =
      fun y => inner ℝ (stdOrthonormalBasis ℝ Y j) (K y (stdOrthonormalBasis ℝ Y i))) :
    pairKernel u K = ∑ i, ∑ j, inner ℝ (u (φ i j)) (stdOrthonormalBasis ℝ Y i) •
      stdOrthonormalBasis ℝ Y j := by
  classical
  unfold pairKernel
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : (fun y => inner ℝ (stdOrthonormalBasis ℝ Y j) (K y (stdOrthonormalBasis ℝ Y i)))
      ∈ testFunctions := hφ i j ▸ (φ i j).property
  rw [dite_eq_left h, show (⟨_, h⟩ : testFunctions) = φ i j from Subtype.ext (hφ i j).symm]

open scoped Pointwise in
/-- Spatial derivatives of a smooth lift vary jointly continuously on a closed slab. -/
private theorem higgs_continuousOn_pairingSlice_iteratedFDeriv {f : ℝ → Torus2 → ℝ}
    {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => f p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (j : ℕ) :
    ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => iteratedFDeriv ℝ j (f p.1 ∘ torusProj) p.2)
      (Icc a b ×ˢ univ) := by
  let Cover := Fin 2 → ℝ
  let S := Icc a b ×ˢ (univ : Set Cover)
  let F (p : ℝ × Cover) := f p.1 (torusProj p.2)
  let L := ContinuousLinearMap.inr ℝ ℝ Cover
  let R := ContinuousMultilinearMap.compContinuousLinearMapL (ι := Fin j)
    (F := ℝ) (fun _ => L)
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  refine (R.continuous.comp_continuousOn
    (hf.continuousOn_iteratedFDerivWithin (by simp) hS)).congr ?_
  intro p hp
  let u : ℝ × Cover := (p.1, 0)
  let G (z : ℝ × Cover) := F (z + u)
  let D := (fun z : ℝ × Cover => z + u) ⁻¹' S
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) G D :=
    hf.comp (contDiff_id.add contDiff_const).contDiffOn (fun _ hz => hz)
  have hSet : D = Icc (a - p.1) (b - p.1) ×ˢ (univ : Set Cover) := by
    ext z
    change (a ≤ z.1 + p.1 ∧ z.1 + p.1 ≤ b) ∧ True ↔
      (a - p.1 ≤ z.1 ∧ z.1 ≤ b - p.1) ∧ True
    simp only [and_true, sub_le_iff_le_add, le_sub_iff_add_le]
  have hD : UniqueDiffOn ℝ D := by
    rw [hSet]
    exact (uniqueDiffOn_Icc (sub_lt_sub_right hab _)).prod uniqueDiffOn_univ
  have hp' : p.1 ∈ Icc a b := hp.1
  have hPre : L ⁻¹' D = univ := by
    ext z
    simp [D, S, L, u, hp']
  have hL : L p.2 ∈ D := by
    change p.2 ∈ L ⁻¹' D
    rw [hPre]
    exact mem_univ _
  have hU : UniqueDiffOn ℝ (L ⁻¹' D) := by rw [hPre]; exact uniqueDiffOn_univ
  have h := L.iteratedFDerivWithin_comp_right hG hD hU hL (i := j) (by simp)
  rw [hPre, iteratedFDerivWithin_univ] at h
  change iteratedFDeriv ℝ j (G ∘ L) p.2 =
    (iteratedFDerivWithin ℝ j G D (L p.2)).compContinuousLinearMap (fun _ => L) at h
  have hGL : G ∘ L = f p.1 ∘ torusProj := by funext z; simp [G, F, L, u]
  have hAdd : L p.2 + u = p := by simp [L, u]
  have hDS : u +ᵥ D = S := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      change y + u ∈ S at hy
      simpa only [vadd_eq_add, add_comm] using hy
    · intro hz
      refine ⟨z - u, ?_, by simp [vadd_eq_add]⟩
      change z - u + u ∈ S
      simpa only [sub_add_cancel] using hz
  have hWithin : iteratedFDerivWithin ℝ j G D (L p.2) =
      iteratedFDerivWithin ℝ j F S p := by
    change iteratedFDerivWithin ℝ j (fun z => F (z + u)) D (L p.2) = _
    rw [iteratedFDerivWithin_comp_add_right, hDS, hAdd]
  rw [hGL, hWithin] at h
  exact h

/-- The spatial seminorm of each scalar kernel entry is continuous up to both slab endpoints. -/
private theorem higgs_continuousOn_cNorm_pairingSlice {f : ℝ → Torus2 → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => f p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (k : ℕ) :
    ContinuousOn (fun r => cNorm k (f r)) (Icc a b) := by
  classical
  unfold cNorm
  refine continuousOn_finsetSum _ fun j _ => ?_
  obtain ⟨lift, hlift⟩ := torusProj_surjective.hasRightInverse
  let D (r : ℝ) (y : Fin 2 → ℝ) := iteratedFDeriv ℝ j (f r ∘ torusProj) y
  have hPeriodic (r : ℝ) {x y : Fin 2 → ℝ} (hxy : torusProj x = torusProj y) :
      D r x = D r y := by
    have hProj (z : Fin 2 → ℝ) : torusProj (z + (y - x)) = torusProj z := by
      funext i
      have hi : (x i : AddCircle (2 * Real.pi)) = (y i : AddCircle (2 * Real.pi)) :=
        congrFun hxy i
      simp [torusProj, hi]
    have hFun : (fun z => (f r ∘ torusProj) (z + (y - x))) = f r ∘ torusProj :=
      funext fun z => congrArg (f r) (hProj z)
    have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := f r ∘ torusProj) j (y - x) x
    rw [hFun, show x + (y - x) = y by abel] at h
    exact h
  let d (r : ℝ) (y : Torus2) := D r (lift y)
  have hDesc (r : ℝ) (y : Fin 2 → ℝ) : d r (torusProj y) = D r y :=
    hPeriodic r (hlift (torusProj y))
  have hd : Continuous (fun p : Icc a b × Torus2 => d p.1 p.2) :=
    continuous_torusLift_slab ((higgs_continuousOn_pairingSlice_iteratedFDeriv hab hf j).congr
      (fun p _ => hDesc p.1 p.2))
  -- On the compact torus, the supremum in each summand is a continuous-map norm.
  let dc : C(Icc a b × Torus2, _) := ⟨_, hd⟩
  have hNorm : Continuous (fun g : C(Torus2, (Fin 2 → ℝ) [×j]→L[ℝ] ℝ) => ‖g‖) :=
    continuous_norm (E := C(Torus2, (Fin 2 → ℝ) [×j]→L[ℝ] ℝ))
  rw [continuousOn_iff_continuous_domRestrict]
  refine (hNorm.comp dc.curry.continuous).congr fun r => ?_
  change ‖dc.curry r‖ = ⨆ y : Fin 2 → ℝ, ‖D r y‖
  rw [ContinuousMap.norm_eq_iSup_norm]
  change (⨆ y : Torus2, ‖d r y‖) = ⨆ y : Fin 2 → ℝ, ‖D r y‖
  simp only [← hDesc, iSup]
  rw [show (fun y => ‖d (r : ℝ) (torusProj y)‖) = (fun y => ‖d (r : ℝ) y‖) ∘ torusProj
    from rfl, torusProj_surjective.range_comp]

/-- Pairing is continuous as the datum approaches its trace and the kernel approaches its slice. -/
private theorem higgs_tendsto_pairKernel_of_negHolderTrace {κ r₀ : ℝ}
    (hκ : 0 < κ) (hκ₂ : κ ≤ 2) (hr₀ : 0 < r₀)
    {K : ℝ → Torus2 → Y →L[ℝ] Y}
    (hK : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => K p.1 (torusProj p.2))
      (Icc 0 r₀ ×ˢ univ)) {U : ℝ → TestDual Y} {u₀ : TestDual Y}
    (hu₀ : IsDistribution u₀)
    (hU : Tendsto (fun r => negHolderNorm (-κ) (U r - u₀)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r => pairKernel (U r) (K r)) (𝓝[>] 0) (𝓝 (pairKernel u₀ (K 0))) := by
  classical
  let I := Fin (Module.finrank ℝ Y)
  let e := stdOrthonormalBasis ℝ Y
  let φ (i j : I) (r : ℝ) (y : Torus2) := inner ℝ (e j) (K r y (e i))
  have hφ (i j : I) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => φ i j p.1 (torusProj p.2)) (Icc 0 r₀ ×ˢ univ) :=
    (((innerSL ℝ (e j)).comp (ContinuousLinearMap.apply ℝ Y (e i))).contDiff).comp_contDiffOn hK
  let ψ (r : ℝ) (i j : I) : testFunctions :=
    if hr : r ∈ Icc 0 r₀ then ⟨φ i j r, contDiff_torusLift_slice (hφ i j) hr⟩ else 0
  have hψ (r : ℝ) (hr : r ∈ Icc 0 r₀) (i j : I) : (ψ r i j : Torus2 → ℝ) = φ i j r := by
    rw [show ψ r i j = ⟨φ i j r, contDiff_torusLift_slice (hφ i j) hr⟩ from dite_eq_left hr]
  have h0 : (0 : ℝ) ∈ Icc 0 r₀ := ⟨le_rfl, hr₀.le⟩
  have hNear : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ∈ Icc 0 r₀ := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr₀)]
      with r hr hr'
    exact ⟨le_of_lt hr, le_of_lt hr'⟩
  have hFilter : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 r₀] 0 :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hNear)
  have hFinite : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), negHolderNorm (-κ) (U r - u₀) ≠ ⊤ :=
    (hU.eventually (Iio_mem_nhds (show (0 : ℝ≥0∞) < ⊤ by simp))).mono fun _ h => ne_of_lt h
  have hReal : Tendsto (fun r => (negHolderNorm (-κ) (U r - u₀)).toReal) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hU
  have hEval (i j : I) : Tendsto (fun r => U r (ψ r i j)) (𝓝[>] 0) (𝓝 (u₀ (ψ 0 i j))) := by
    have hNorm : Tendsto (fun r => cNorm 6 (φ i j r)) (𝓝[>] 0) (𝓝 (cNorm 6 (φ i j 0))) :=
      ((higgs_continuousOn_cNorm_pairingSlice hr₀ (hφ i j) 6) 0 h0).mono_left hFilter
    have hErr : Tendsto (fun r => (U r - u₀) (ψ r i j)) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun r =>
        negNormOrderConst * (negHolderNorm (-κ) (U r - u₀)).toReal * cNorm 6 (φ i j r)) ?_ ?_
      · filter_upwards [hNear, hFinite] with r hr hrFin
        simpa only [hψ r hr i j] using norm_apply_le_negHolderNorm_mul_cNorm hκ hκ₂ hrFin (ψ r i j)
      · simpa only [mul_zero, zero_mul] using (hReal.const_mul negNormOrderConst).mul hNorm
    obtain ⟨k, C, hC⟩ := hu₀
    have hDiff : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) =>
        φ i j p.1 (torusProj p.2) - φ i j 0 (torusProj p.2)) (Icc 0 r₀ ×ˢ univ) :=
      (hφ i j).sub ((contDiff_torusLift_slice (hφ i j) h0).comp contDiff_snd).contDiffOn
    have hMove : Tendsto (fun r => u₀ (ψ r i j - ψ 0 i j)) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun r => C * cNorm k (fun y => φ i j r y - φ i j 0 y)) ?_ ?_
      · filter_upwards [hNear] with r hr
        have hTest : ((ψ r i j - ψ 0 i j : testFunctions) : Torus2 → ℝ) =
            fun y => φ i j r y - φ i j 0 y := by
          rw [Submodule.coe_sub, hψ r hr i j, hψ 0 h0 i j]
          rfl
        simpa only [hTest] using hC (ψ r i j - ψ 0 i j)
      · have h := ((higgs_continuousOn_cNorm_pairingSlice (f := fun r y => φ i j r y - φ i j 0 y)
          hr₀ hDiff k) 0 h0).mono_left hFilter
        have hZero : cNorm k (fun y => φ i j 0 y - φ i j 0 y) = 0 := by
          simp [cNorm, Function.comp_def, iteratedFDeriv_fun_zero]
        simpa only [hZero, mul_zero] using h.const_mul C
    apply (tendsto_sub_nhds_zero_iff).mp
    refine (by simpa only [zero_add] using hErr.add hMove : Tendsto _ _ _).congr ?_
    intro r
    simp only [LinearMap.sub_apply, map_sub]
    abel
  have hSum := tendsto_finsetSum Finset.univ fun (i : I) _ =>
    tendsto_finsetSum Finset.univ fun (j : I) _ =>
      (((innerSL ℝ (e i)).continuous.tendsto _).comp (hEval i j)).smul_const (e j)
  have hInner (i : I) (z : Y) : inner ℝ (e i) z = inner ℝ z (e i) := real_inner_comm _ _
  simp only [Function.comp_def, innerSL_apply_apply, hInner] at hSum
  rw [higgs_pairKernel_eq_sum_of_matrix_entries u₀ (K 0) (ψ 0) (hψ 0 h0)]
  refine hSum.congr' ?_
  filter_upwards [hNear] with r hr
  exact (higgs_pairKernel_eq_sum_of_matrix_entries (U r) (K r) (ψ r) (hψ r hr)).symm

/-- A positive-time kernel representation passes to the negative Hölder initial trace. -/
private theorem higgs_apply_eq_pairKernel_of_negHolderTrace {κ r₀ b : ℝ}
    (hκ : 0 < κ) (hκ₂ : κ ≤ 2) (hr₀ : 0 < r₀) {K : ℝ → Torus2 → Y →L[ℝ] Y}
    (hK : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => K p.1 (torusProj p.2))
      (Icc 0 r₀ ×ˢ univ))
    {v : ℝ → C(Torus2, Y)} {w : ℝ → TestDual Y} {u₀ : TestDual Y}
    (hw : IsContNegHolderOn (-κ) (Icc 0 r₀) w) (hw₀ : w 0 = u₀)
    (hRep : ∀ r ∈ Ioc 0 r₀, IsRepresentedBy (w r) (v r)) (x : Torus2)
    (hEq : ∀ r ∈ Ioc 0 r₀, v b x = ∫ y, K r y (v r y)) :
    v b x = pairKernel u₀ (K 0) := by
  have h0 : (0 : ℝ) ∈ Icc 0 r₀ := ⟨le_rfl, hr₀.le⟩
  have hNear : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ∈ Ioc 0 r₀ := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr₀)]
      with r hr hr'
    exact ⟨hr, hr'.le⟩
  have hFilter : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 r₀] 0 :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (hNear.mono fun _ hr => Ioc_subset_Icc_self hr))
  have hTrace := (hw.2 0 h0).mono_left hFilter
  rw [hw₀] at hTrace
  have hu₀ : u₀ ∈ negHolderSpace (-κ) := hw₀ ▸ hw.1 0 h0
  obtain ⟨huDist, f, F, hf, hF⟩ := hu₀
  let c (n : ℕ) : C(Torus2, Y) :=
    ⟨f n, continuous_of_continuous_comp_torusProj (hf n).1.continuous⟩
  -- Reindex the smooth approximants at positive times so their difference from v has zero trace.
  let n (r : ℝ) := ⌊r⁻¹⌋₊
  have hn : Tendsto n (𝓝[>] 0) atTop := tendsto_nat_floor_atTop.comp tendsto_inv_nhdsGT_zero
  have hApprox : Tendsto (fun r => negHolderNorm (-κ) (F (n r) - u₀)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, ← neg_sub (u₀) (F (n _)), negHolderNorm_neg] using hF.comp hn
  have hRepF (m : ℕ) : IsRepresentedBy (F m) (c m) := (hf m).2
  have hDistF (m : ℕ) : IsDistribution (F m) := by
    let hI := integrable_of_continuous_torus (c m).continuous
    rw [(hRepF m).testDual_eq (isRepresentedBy_integralTestDual _ hI)]
    exact isDistribution_integralTestDual _ hI
  have hDifference : Tendsto (fun r => negHolderNorm (-κ) (w r - F (n r))) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using hTrace.add hApprox) (.of_forall fun _ => zero_le) ?_
    filter_upwards [hNear] with r hr
    rw [show w r - F (n r) = (w r - u₀) + -(F (n r) - u₀) by abel]
    exact (negHolderNorm_add_le_of_isDistribution (neg_lt_zero.mpr hκ)
      ((hw.1 r (Ioc_subset_Icc_self hr)).1.sub huDist) ((hDistF (n r)).sub huDist).neg).trans_eq
        (by rw [negHolderNorm_neg])
  have hRepDifference (r : ℝ) (hr : r ∈ Ioc 0 r₀) :
      IsRepresentedBy (w r - F (n r)) (v r - c (n r)) := by
    rw [(hRep r hr).testDual_eq (isRepresentedBy_torusContinuousTestDual (v r)),
      (hRepF (n r)).testDual_eq (isRepresentedBy_torusContinuousTestDual (c (n r))), ← map_sub]
    exact isRepresentedBy_torusContinuousTestDual _
  have hErr := tendsto_integral_apply_of_negHolderTrace hκ hκ₂ hr₀ K hK
    (fun r => v r - c (n r)) (fun r => w r - F (n r)) hRepDifference hDifference
  have hPair := higgs_tendsto_pairKernel_of_negHolderTrace hκ hκ₂ hr₀ hK huDist hApprox
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
    (by simpa only [zero_add] using hErr.add hPair) ?_
  filter_upwards [hNear] with r hr
  have hKs := contDiff_torusLift_slice hK (Ioc_subset_Icc_self hr)
  have hKc := continuous_of_continuous_comp_torusProj hKs.continuous
  rw [hEq r hr, pairKernel_eq_integral_of_isRepresentedBy (hRepF (n r)) (c (n r)).continuous hKs]
  simp only [ContinuousMap.sub_apply, map_sub]
  rw [integral_sub (integrable_of_continuous_torus (hKc.clm_apply (v r).continuous))
    (integrable_of_continuous_torus (hKc.clm_apply (c (n r)).continuous)), sub_add_cancel]

/-- Internal (L13161–13179). Restart the classical evolution at a positive time. Use
`contDiff_torusLift_slice`, the kernel's smooth-data clause and
`eqOn_isClassicalSolOn_covLap`, as in `scalarPropagation_eq_kernelIntegral_of_pos`. -/
theorem IsCovHeatPropagation.eq_kernelIntegral_of_pos
    {act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y}
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {κ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2)) (Ioc 0 T ×ˢ univ))
    {u₀ : TestDual Y} {v : ℝ → Torus2 → Y}
    (hv : IsCovHeatPropagation act κ T B u₀ v)
    {p : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hp : IsCovHeatKernel act T B p)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T) (x : Torus2) :
    v t x = ∫ y, p s y t x (v s y) := by
  have hsT : s < T := hst.trans_le ht
  have hSub : Icc s T ⊆ Ioc 0 T := fun _ hr => ⟨hs.trans_le hr.1, hr.2⟩
  have hsmooth := contDiff_torusLift_slice hv.1.1 ⟨hs, hsT.le⟩
  obtain ⟨w, hw, hws, hwp⟩ := hp.2 s ⟨hs, hsT⟩ (v s) hsmooth
  have hv' : IsClassicalSolOn (fun r => covLap act (B r)) (Icc s T) v :=
    ⟨hv.1.1.mono (prod_mono_left hSub), fun r hr y => hv.1.2 r (interior_mono hSub hr) y⟩
  have hEq := eqOn_isClassicalSolOn_covLap act hskew hsT
    (hB.mono (prod_mono_left hSub)) hv' hw hws.symm
  exact (congrFun (hEq ⟨hst.le, ht⟩) x).trans (hwp t ⟨hst, ht⟩ x)

/-- Internal (L13161–13179). Use the positive-time restart and the closed-source
kernel's positive-slice identity in `higgs_apply_eq_pairKernel_of_negHolderTrace`. Then
`pairKernel_eq_integral_of_isRepresentedBy` evaluates the pairing for continuous data. -/
theorem IsCovHeatPropagation.apply_eq_integral_sourceSlice
    {act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y}
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {κ T r₀ b : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2)) (Ioc 0 T ×ˢ univ))
    {u₀ : TestDual Y} {v : ℝ → Torus2 → Y}
    (hv : IsCovHeatPropagation act κ T B u₀ v) (hκ : 0 < κ) (hκ₂ : κ ≤ 2)
    {f : Torus2 → Y} (hu₀ : IsRepresentedBy u₀ f) (hf : Continuous f)
    {p : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hp : IsCovHeatKernel act T B p)
    (hr₀ : 0 < r₀) (hrb : r₀ < b) (hbT : b ≤ T) (x : Torus2)
    {K : ℝ → Torus2 → Torus2 → Y →L[ℝ] Y}
    (hK : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
        K q.1 (torusProj q.2.1) (torusProj q.2.2)) (Icc 0 r₀ ×ˢ univ))
    (hKId : ∀ r ∈ Ioc 0 r₀, ∀ y x', K r y x' = p r y b x') :
    v b x = ∫ z, K 0 z x (f z) := by
  classical
  obtain ⟨w, hw, hw₀, hRep⟩ := hv.2.1
  let vc (r : ℝ) : C(Torus2, Y) :=
    if hr : r ∈ Ioc 0 T then
      ⟨v r, continuous_of_continuous_comp_torusProj
        (contDiff_torusLift_slice hv.1.1 hr).continuous⟩
    else 0
  have hvc (r : ℝ) (hr : r ∈ Ioc 0 T) : (vc r : Torus2 → Y) = v r := by
    simp only [vc, dite_eq_left hr, ContinuousMap.coe_mk]
  have hr₀T : r₀ ≤ T := hrb.le.trans hbT
  have hSub : Icc (0 : ℝ) r₀ ⊆ Icc 0 T := Icc_subset_Icc_right hr₀T
  have hw' : IsContNegHolderOn (-κ) (Icc 0 r₀) w :=
    ⟨fun r hr => hw.1 r (hSub hr),
      fun r hr => (hw.2 r (hSub hr)).mono_left (nhdsWithin_mono r hSub)⟩
  have hRep' (r : ℝ) (hr : r ∈ Ioc 0 r₀) : IsRepresentedBy (w r) (vc r) := by
    have hrT : r ∈ Ioc 0 T := Ioc_subset_Ioc_right hr₀T hr
    rw [hvc r hrT]
    exact hRep r hrT
  have hb : b ∈ Ioc 0 T := ⟨hr₀.trans hrb, hbT⟩
  have hEq (r : ℝ) (hr : r ∈ Ioc 0 r₀) :
      vc b x = ∫ y, K r y x (vc r y) := by
    have hrT : r ∈ Ioc 0 T := Ioc_subset_Ioc_right hr₀T hr
    simp only [hvc b hb, hvc r hrT, hKId r hr]
    exact hv.eq_kernelIntegral_of_pos hskew hB hp hr.1 (hr.2.trans_lt hrb) hbT x
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have hKx : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => K q.1 (torusProj q.2) (torusProj ξ))
      (Icc 0 r₀ ×ˢ univ) :=
    hK.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
      (fun q hq => ⟨hq.1, mem_univ _⟩)
  have hPair := higgs_apply_eq_pairKernel_of_negHolderTrace hκ hκ₂ hr₀ hKx hw' hw₀
    hRep' (torusProj ξ) hEq
  rw [hvc b hb] at hPair
  have hZero : (0 : ℝ) ∈ Icc 0 r₀ := ⟨le_rfl, hr₀.le⟩
  have hKzero := contDiff_torusLift_slice (f := fun r y => K r y (torusProj ξ)) hKx hZero
  exact hPair.trans (pairKernel_eq_integral_of_isRepresentedBy hu₀ hf hKzero)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ Y] in
/-- Internal (L13161–13174). Restrict the smooth classical propagation to a positive time
with `contDiff_torusLift_slice`, then descend continuity through `torusProj`. -/
theorem continuous_of_isCovHeatPropagation
    {act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y} {κ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {u₀ : TestDual Y} {v : ℝ → Torus2 → Y} (hv : IsCovHeatPropagation act κ T B u₀ v)
    {b : ℝ} (hb : b ∈ Ioc 0 T) : Continuous (v b) := by
  exact continuous_of_continuous_comp_torusProj (contDiff_torusLift_slice hv.1.1 hb).continuous

end Scalar

section Higgs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (L13161–13179). Apply the represented-datum formula to every vector in the
pre-jump terminal slice. The slice is smooth by the positive-gap kernel hypothesis.
Move evaluation through the integral using `ContinuousLinearMap.integral_apply` and
`integrable_kernel_comp_of_continuous`. The two times are in physical coordinates. -/
theorem higgsJumpKernel_eq_integral_comp_of_isCovHeatPropagation (S : YMHSetting n 𝔤 V)
    {a σ t κ r₀ : ℝ} {B Bm : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc σ (a + 2)) B)
    {pm pp Pg : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hpm : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
      (σ - a) (fun τ => Bm (a + τ)) pm)
    (hpp : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
      (a + 2 - σ) (fun τ => B (σ + τ)) pp)
    (hr₀ : 0 < r₀) (hrb : r₀ < t - σ) (ht : t ≤ a + 2)
    (hκ : 0 < κ) (hκ₂ : κ ≤ 2)
    {K : ℝ → Torus2 → Torus2 → V →L[ℝ] V}
    (hK : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
        K q.1 (torusProj q.2.1) (torusProj q.2.2)) (Icc 0 r₀ ×ˢ univ))
    (hKId : ∀ r ∈ Ioc 0 r₀, ∀ y x, K r y x = pp r y (t - σ) x)
    (hprop : ∀ s ∈ Ioo a σ, ∀ y v, ∃ u₀ : TestDual V,
      IsRepresentedBy u₀ (fun z => pm (s - a) y (σ - a) z v) ∧
      IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
        κ (a + 2 - σ) (fun τ => B (σ + τ)) u₀
        (fun τ x => Pg s y (σ + τ) x v)) :
    ∀ s ∈ Ioo a σ, ∀ y x,
      Pg s y t x = ∫ z, (K 0 z x).comp (pm (s - a) y (σ - a) z) := by
  intro s hs y x
  have hShift : IsYMFlowOn S (Ioc 0 (a + 2 - σ)) (fun τ => B (σ + τ)) :=
    (hB.comp_const_add σ).mono fun r hr =>
      show σ + r ∈ Icc σ (a + 2) from ⟨by linarith [hr.1], by linarith [hr.2]⟩
  obtain ⟨η, rfl⟩ := torusProj_surjective y
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have hPre : Continuous (fun z => pm (s - a) (torusProj η) (σ - a) z) := by
    apply continuous_of_continuous_comp_torusProj
    exact continuousOn_univ.mp (hpm.1.continuousOn.comp
      (continuous_const.prodMk (continuous_const.prodMk
        (continuous_const.prodMk continuous_id))).continuousOn
      (fun _ _ => ⟨sub_pos.mpr hs.1, sub_lt_sub_right hs.2 a, le_rfl⟩))
  have hPost : Continuous (fun z => K 0 z (torusProj ξ)) := by
    apply continuous_of_continuous_comp_torusProj
    exact continuousOn_univ.mp (hK.continuousOn.comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
      (fun _ _ => ⟨⟨le_rfl, hr₀.le⟩, mem_univ _⟩))
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.integral_apply (integrable_kernel_comp_of_continuous hPre hPost)]
  obtain ⟨u₀, hu₀, hv⟩ := hprop s hs (torusProj η) v
  have hTime : σ + (t - σ) = t := by ring
  simpa only [hTime, ContinuousLinearMap.comp_apply] using
    hv.apply_eq_integral_sourceSlice S.inner_rhoStar_left hShift.1 hκ hκ₂ hu₀
      (hPre.clm_apply continuous_const) hpp hr₀ hrb (sub_le_sub_right ht σ) (torusProj ξ) hK hKId

/-- Internal (L13175–13181). Apply the pre-jump diamagnetic bound
`Proofs.norm_isCovHeatKernel_le_torusHeatKernel_of_skew` and the bound for the closed
source face. Then use `norm_integral_kernel_comp_le_torusHeatKernel_add` with unit losses. -/
theorem norm_higgsJumpKernel_le (S : YMHSetting n 𝔤 V)
    {a σ t : ℝ} (hσt : σ < t)
    {Bm : ℝ → Torus2 → OneFormVal 𝔤} (hBm : IsYMFlowOn S (Ioc a σ) Bm)
    {pm Pg : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hpm : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
      (σ - a) (fun τ => Bm (a + τ)) pm)
    {K₀ : Torus2 → Torus2 → V →L[ℝ] V}
    (hKbound : ∀ z x, ‖K₀ z x‖ ≤ torusHeatKernel (t - σ) (x - z))
    (hGlue : ∀ s ∈ Ioo a σ, ∀ y x,
      Pg s y t x = ∫ z, (K₀ z x).comp (pm (s - a) y (σ - a) z)) :
    ∀ s ∈ Ioo a σ, ∀ y x, ‖Pg s y t x‖ ≤ torusHeatKernel (t - s) (x - y) := by
  intro s hs y x
  have hPre (z : Torus2) :
      ‖pm (s - a) y (σ - a) z‖ ≤ torusHeatKernel (σ - s) (z - y) := by
    rw [← sub_sub_sub_cancel_right σ s a]
    refine Proofs.norm_isCovHeatKernel_le_torusHeatKernel_of_skew
      ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) S.inner_rhoStar_left
      hpm (sub_pos.mpr hs.1) (sub_lt_sub_right hs.2 a) le_rfl (fun r hr => ?_) y z
    exact (contDiff_torusLift_slice hBm.1
      (show a + r ∈ Ioc a σ from
        ⟨by linarith [hs.1, hr.1], by linarith [hr.2]⟩)).of_le (by simp)
  rw [hGlue s hs y x]
  have hComp := norm_integral_kernel_comp_le_torusHeatKernel_add
    (G := 1) (H := 1) (sub_pos.mpr hs.2) (sub_pos.mpr hσt)
    (fun z => by simpa only [one_mul] using hPre z)
    (fun z => by simpa only [one_mul] using hKbound z x)
  simpa only [one_mul, show (σ - s) + (t - σ) = t - s by ring] using hComp

/-- Internal (L13169–13179). Differentiate the positive-gap pre-jump kernel under
the integral using `contDiffOn_torusIntegral_comp_of_lift` on the open source window. -/
theorem contDiffOn_higgsJumpKernel_source (S : YMHSetting n 𝔤 V)
    {a σ t : ℝ} {Bm : ℝ → Torus2 → OneFormVal 𝔤}
    {pm Pg : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hpm : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
      (σ - a) (fun τ => Bm (a + τ)) pm)
    {K₀ : Torus2 → Torus2 → V →L[ℝ] V} (hK₀ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => K₀ (torusProj p.1) (torusProj p.2)))
    (hGlue : ∀ s ∈ Ioo a σ, ∀ y x,
      Pg s y t x = ∫ z, (K₀ z x).comp (pm (s - a) y (σ - a) z)) (x : Torus2) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => Pg q.1 (torusProj q.2) t x) (Ioo a σ ×ˢ univ) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have hSlice : ContDiff ℝ (⊤ : ℕ∞) (fun η : Fin 2 → ℝ => K₀ (torusProj η) (torusProj ξ)) :=
    hK₀.comp (contDiff_id.prodMk contDiff_const)
  -- The extra coordinate puts the parameter in the same universe as the operators.
  let U : Set ((ℝ × (Fin 2 → ℝ)) × V) := (Ioo a σ ×ˢ univ) ×ˢ univ
  let F (q : (ℝ × (Fin 2 → ℝ)) × V) (z : Torus2) :=
    (K₀ z (torusProj ξ)).comp (pm (q.1.1 - a) (torusProj q.1.2) (σ - a) z)
  have hPre : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ((ℝ × (Fin 2 → ℝ)) × V) × (Fin 2 → ℝ) =>
        pm (q.1.1.1 - a) (torusProj q.1.1.2) (σ - a) (torusProj q.2)) (U ×ˢ univ) := by
    have hParam : ContDiff ℝ (⊤ : ℕ∞)
        (fun q : ((ℝ × (Fin 2 → ℝ)) × V) × (Fin 2 → ℝ) => q.1.1) :=
      contDiff_fst.comp contDiff_fst
    exact hpm.1.comp
      ((((contDiff_fst.comp hParam).sub contDiff_const).prodMk
        ((contDiff_snd.comp hParam).prodMk (contDiff_const.prodMk contDiff_snd))).contDiffOn)
      (fun _ hq => ⟨sub_pos.mpr hq.1.1.1.1, sub_lt_sub_right hq.1.1.1.2 a, le_rfl⟩)
  have hF : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ((ℝ × (Fin 2 → ℝ)) × V) × (Fin 2 → ℝ) => F q.1 (torusProj q.2))
      (U ×ˢ univ) :=
    ((hSlice.comp contDiff_snd).contDiffOn).clm_comp hPre
  have hInt := contDiffOn_torusIntegral_of_lift
    (show IsOpen U from (isOpen_Ioo.prod isOpen_univ).prod isOpen_univ) hF
  refine (hInt.comp (contDiff_id.prodMk (contDiff_const (c := (0 : V)))).contDiffOn
    (fun q hq => show (q, (0 : V)) ∈ U from ⟨hq, mem_univ _⟩)).congr ?_
  intro q hq
  exact hGlue q.1 hq.1 (torusProj q.2) (torusProj ξ)

/-- Internal (L13169–13179). Use the positive-gap continuity of the pre-jump slice
and continuity of the parametric integral on the compact torus, as in
`continuous_jumpKernel_field`. -/
theorem continuous_higgsJumpKernel_target (S : YMHSetting n 𝔤 V)
    {a σ t : ℝ} {Bm : ℝ → Torus2 → OneFormVal 𝔤}
    {pm Pg : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hpm : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
      (σ - a) (fun τ => Bm (a + τ)) pm)
    {K₀ : Torus2 → Torus2 → V →L[ℝ] V} (hK₀ : Continuous (Function.uncurry K₀))
    (hGlue : ∀ s ∈ Ioo a σ, ∀ y x,
      Pg s y t x = ∫ z, (K₀ z x).comp (pm (s - a) y (σ - a) z)) :
    ∀ s ∈ Ioo a σ, Continuous (fun q : Torus2 × Torus2 => Pg s q.1 t q.2) := by
  intro s hs
  have hPre : Continuous (fun q : Torus2 × Torus2 => pm (s - a) q.1 (σ - a) q.2) := by
    apply (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
    let Q (q : (Fin 2 → ℝ) × (Fin 2 → ℝ)) := (s - a, q.1, σ - a, q.2)
    have hQ : Continuous Q :=
      continuous_const.prodMk (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
    exact continuousOn_univ.mp (hpm.1.continuousOn.comp hQ.continuousOn
      (fun _ _ => ⟨sub_pos.mpr hs.1, sub_lt_sub_right hs.2 a, le_rfl⟩))
  let F (q : Torus2 × Torus2) (z : Torus2) :=
    (K₀ z q.2).comp (pm (s - a) q.1 (σ - a) z)
  have hF : Continuous (Function.uncurry F) :=
    (hK₀.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).clm_comp
      (hPre.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  have hInt : Continuous (fun q => ∫ z, F q z) := by
    simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
      (μ := (volume : Measure Torus2)) hF isCompact_univ
  exact hInt.congr fun q => (hGlue s hs q.1 q.2).symm

private theorem exists_higgs_torusHeatKernel_bound_of_pos_lag {l u : ℝ} (hl : 0 < l) :
    ∃ D : ℝ, 0 < D ∧ ∀ d ∈ Icc l u, ∀ z : Torus2, torusHeatKernel d z ≤ D := by
  have hcont : Continuous (fun z : Ioi (0 : ℝ) × Torus2 => torusHeatKernel z.1 z.2) :=
    continuous_torusLift_slab contDiffOn_torusHeatKernel_lift.continuousOn
  have hcont' : ContinuousOn (fun z : ℝ × Torus2 => torusHeatKernel z.1 z.2)
      (Icc l u ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hcont.comp
      (((continuous_fst.comp continuous_subtype_val).subtype_mk
        (fun z => hl.trans_le z.property.1.1)).prodMk
        (continuous_snd.comp continuous_subtype_val))
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hcont'
  exact ⟨max 1 M, zero_lt_one.trans_le (le_max_left _ _), fun d hd z =>
    (le_abs_self _).trans ((hM (d, z) ⟨hd, mem_univ _⟩).trans (le_max_right _ _))⟩

omit [FiniteDimensional ℝ V] in
/-- Internal (L13175–13179). The flat kernel is uniformly bounded on the compact
lag interval `[t - σ, t - a]` times the torus. Follow the proof of
`exists_torusHeatKernel_bound_of_pos_lag` in `ShiftedFieldKernels`. -/
theorem exists_norm_higgsJumpKernel_le_uniform {a σ t : ℝ} (hσt : σ < t)
    {Pg : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hBound : ∀ s ∈ Ioo a σ, ∀ y x, ‖Pg s y t x‖ ≤ torusHeatKernel (t - s) (x - y)) :
    ∃ C : ℝ, ∀ x, ∀ s ∈ Ioo a σ, ∀ y, ‖Pg s y t x‖ ≤ C := by
  obtain ⟨C, -, hHeat⟩ := exists_higgs_torusHeatKernel_bound_of_pos_lag
    (u := t - a) (sub_pos.mpr hσt)
  refine ⟨C, fun x s hs y => (hBound s hs y x).trans (hHeat (t - s) ?_ (x - y))⟩
  exact ⟨sub_le_sub_left hs.2.le t, sub_le_sub_left hs.1.le t⟩

private theorem higgsJump_windowKernel_measurable {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a σ : ℝ} {K : Torus2 → ℝ → Torus2 → E →L[ℝ] F}
    (hSmooth : ∀ x, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => K x z.1 (torusProj z.2))
      (Ioo a σ ×ˢ univ))
    (hcont : ∀ s ∈ Ioo a σ, ∀ y, Continuous fun x => K x s y) :
    @Measurable (Torus2 × (ℝ × Torus2)) (E →L[ℝ] F) _ (borel _)
      (fun p => (Prod.fst ⁻¹' Ioo a σ).indicator (fun z => K p.1 z.1 z.2) p.2) := by
  classical
  let : MeasurableSpace (E →L[ℝ] F) := borel _
  let : BorelSpace (E →L[ℝ] F) := ⟨rfl⟩
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioo a σ
  refine measurable_uncurry_of_measurable_of_continuous_torus
    (J := fun x => D.indicator (fun z => K x z.1 z.2)) (fun x => ?_) (fun z => ?_)
  · have hQ : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) torusProj) :=
      IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap
    have hc : ContinuousOn (fun z : ℝ × Torus2 => K x z.1 z.2) D := by
      have hD : D = Ioo a σ ×ˢ (univ : Set Torus2) := by
        ext z
        simp [D]
      rw [hD]
      apply continuousOn_iff_continuous_domRestrict.2
      apply (hQ.restrictPreimage (Ioo a σ ×ˢ (univ : Set Torus2))).continuous_comp_iff.1
      exact continuousOn_iff_continuous_domRestrict.1 (hSmooth x).continuousOn
    exact hc.measurable_piecewise continuousOn_const (measurableSet_Ioo.preimage measurable_fst)
  · by_cases hz : z ∈ D
    · simpa only [indicator_of_mem hz] using hcont z.1 hz z.2
    · simpa only [indicator_of_notMem hz] using
        (continuous_const (y := (0 : E →L[ℝ] F)) : Continuous fun _ : Torus2 => _)

private theorem higgsJump_integral_window_of_slice_bound {a σ : ℝ} (haσ : a ≤ σ)
    {f : ℝ × Torus2 → ℝ} {C : ℝ}
    (hm : AEStronglyMeasurable f (volume.restrict (Prod.fst ⁻¹' Ioo a σ)))
    (hf₀ : ∀ z, 0 ≤ f z)
    (hf : ∀ s ∈ Ioo a σ, Integrable (fun y => f (s, y)) ∧ (∫ y, f (s, y)) ≤ C) :
    IntegrableOn f (Prod.fst ⁻¹' Ioo a σ) ∧
      (∫ z in Prod.fst ⁻¹' Ioo a σ, f z) ≤ C * (σ - a) := by
  rw [IntegrableOn]
  rw [show (Prod.fst ⁻¹' Ioo a σ : Set (ℝ × Torus2)) = Ioo a σ ×ˢ univ by
    ext z; simp, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hm ⊢
  have hs : ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioo a σ), s ∈ Ioo a σ :=
    ae_restrict_mem measurableSet_Ioo
  have hrow : Integrable (fun s => ∫ y, f (s, y)) (volume.restrict (Ioo a σ)) :=
    (integrable_const C).mono_nonneg hm.integral_prod_right'
      (Filter.Eventually.of_forall fun s => integral_nonneg fun y => hf₀ (s, y))
      (hs.mono fun s hs => (hf s hs).2)
  have hi : Integrable f ((volume.restrict (Ioo a σ)).prod (volume : Measure Torus2)) :=
    (integrable_prod_iff hm).2 ⟨hs.mono fun s hs => (hf s hs).1, by
      simpa only [Real.norm_of_nonneg (hf₀ _)] using hrow⟩
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  calc
    _ ≤ ∫ _s in Ioo a σ, C := integral_mono_ae hrow (integrable_const C)
      (hs.mono fun s hs => (hf s hs).2)
    _ = C * (σ - a) := by simp [Real.volume_real_Ioo_of_le haσ, mul_comm]

/-- Internal (L13172–13181). Apply
`integral_sum_sq_integral_inner_le_of_norm_le_torusHeatKernel` with `G = ‖Φ‖² • Φ`
at fixed source time. Use row and target continuity for joint measurability, then
product integration. Record integrability to certify the real kernel-square integral. -/
theorem setIntegral_sum_sq_integral_inner_norm_sq_smul_higgsJumpKernel_le
    {a σ t : ℝ} (haσ : a < σ) (hσt : σ < t)
    {Pg : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hSmooth : ∀ x, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => Pg q.1 (torusProj q.2) t x) (Ioo a σ ×ˢ univ))
    (hCont : ∀ s ∈ Ioo a σ, Continuous (fun q : Torus2 × Torus2 => Pg s q.1 t q.2))
    (hBound : ∀ s ∈ Ioo a σ, ∀ y x, ‖Pg s y t x‖ ≤ torusHeatKernel (t - s) (x - y))
    {Φ : Torus2 → V} (hΦ : Continuous Φ) {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ V) :
    IntegrableOn (fun z : ℝ × Torus2 =>
      ∑ i, (∫ x, inner ℝ (‖Φ x‖ ^ 2 • Φ x) (Pg z.1 z.2 t x (e i))) ^ 2)
      (Prod.fst ⁻¹' Ioo a σ) ∧
    (∫ z : ℝ × Torus2 in Prod.fst ⁻¹' Ioo a σ,
      ∑ i, (∫ x, inner ℝ (‖Φ x‖ ^ 2 • Φ x) (Pg z.1 z.2 t x (e i))) ^ 2) ≤
      (σ - a) * ∫ x, ‖Φ x‖ ^ 6 := by
  let G : Torus2 → V := fun x => ‖Φ x‖ ^ 2 • Φ x
  have hG : MemLp G 2 :=
    ((hΦ.norm.pow 2).smul hΦ).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hG_sq (x : Torus2) : ‖G x‖ ^ 2 = ‖Φ x‖ ^ 6 := by
    rw [show G x = ‖Φ x‖ ^ 2 • Φ x from rfl, norm_smul,
      Real.norm_of_nonneg (sq_nonneg _)]
    ring
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioo a σ
  let ν : Measure (ℝ × Torus2) := volume.restrict D
  let : MeasurableSpace (V →L[ℝ] V) := borel _
  let : BorelSpace (V →L[ℝ] V) := ⟨rfl⟩
  have hK := higgsJump_windowKernel_measurable (K := fun x s y => Pg s y t x) hSmooth
    (fun s hs y => (hCont s hs).comp (continuous_const.prodMk continuous_id))
  have hD : MeasurableSet D := measurableSet_Ioo.preimage measurable_fst
  have hPg : AEStronglyMeasurable
      (fun z : (ℝ × Torus2) × Torus2 => Pg z.1.1 z.1.2 t z.2) (ν.prod volume) := by
    have hKm : Measurable (fun z : (ℝ × Torus2) × Torus2 =>
        D.indicator (fun w => Pg w.1 w.2 t z.2) z.1) := hK.comp measurable_swap
    apply hKm.aestronglyMeasurable.congr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hD)] with z hz
    exact indicator_of_mem hz _
  have hm : AEStronglyMeasurable
      (fun z : ℝ × Torus2 => ∑ i, (∫ x, inner ℝ (G x) (Pg z.1 z.2 t x (e i))) ^ 2) ν := by
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
    exact (hG.aestronglyMeasurable.comp_snd.inner (𝕜 := ℝ)
      ((ContinuousLinearMap.apply ℝ V (e i)).continuous.comp_aestronglyMeasurable
        hPg)).integral_prod_right'.pow 2
  have hb := higgsJump_integral_window_of_slice_bound (C := ∫ x, ‖G x‖ ^ 2)
    haσ.le hm (fun z => by positivity) (fun s hs => by
      simpa only [one_pow, one_mul] using
        integral_sum_sq_integral_inner_le_of_norm_le_torusHeatKernel (c := 1)
          (sub_pos.mpr (hs.2.trans hσt)) (hCont s hs)
          (fun y x => by simpa only [one_mul] using hBound s hs y x) hG e)
  refine ⟨hb.1, hb.2.trans_eq ?_⟩
  simp only [hG_sq, mul_comm]

/-- Internal (L13163–13181). Express the sixth moment using
`eLpNorm_eq_lintegral_rpow_enorm_toReal`, the Bochner-to-lintegral conversion for the continuous
nonnegative integrand, and the ENNReal power identities. -/
theorem ofReal_sqrt_integral_norm_pow_six_eq_eLpNorm_cube
    {Φ : Torus2 → V} (hΦ : Continuous Φ) :
    ENNReal.ofReal (Real.sqrt (∫ x, ‖Φ x‖ ^ 6)) = eLpNorm Φ 6 volume ^ 3 := by
  have hInt : Integrable (fun x => ‖Φ x‖ ^ 6) volume :=
    (hΦ.norm.pow 6).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hMoment :
      (∫⁻ x : Torus2, ENNReal.ofReal (‖Φ x‖ ^ 6)) =
        ∫⁻ x : Torus2, ‖Φ x‖ₑ ^ (6 : ℝ) := by
    apply lintegral_congr
    intro x
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    exact (ENNReal.rpow_natCast ‖Φ x‖ₑ 6).symm
  have hPower (r : ℝ≥0∞) : (r ^ (1 / 6 : ℝ)) ^ (3 : ℕ) = r ^ (1 / 2 : ℝ) := by
    rw [← ENNReal.rpow_natCast _ 3, ← ENNReal.rpow_mul,
      show (1 / 6 : ℝ) * (↑(3 : ℕ) : ℝ) = 1 / 2 by norm_num]
  rw [ofReal_sqrt_integral_eq_lintegral_rpow_half hInt
    (Eventually.of_forall fun x => pow_nonneg (norm_nonneg (Φ x)) _), hMoment,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hΦ.aestronglyMeasurable,
    ENNReal.toReal_ofNat, hPower]

end Higgs

end YangMillsGlobal

end
