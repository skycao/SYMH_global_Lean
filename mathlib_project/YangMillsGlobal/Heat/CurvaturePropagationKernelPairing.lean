/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import YangMillsGlobal.Frozen.Analysis.IsRepresentedBy
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagationCurv
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Frozen.SYMHEps.PairKernel
public import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Compact
import YangMillsGlobal.Gauge.FourierDensity
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Heat.CurvatureKernelBounds
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantComparison
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantRemainder

/-! # Curvature propagation as a kernel pairing

Internal helpers for #107. The frozen propagation is the pairing of its initial datum with
the source slice of the slab kernel (L6229–6243, L12454, L14155). -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Interval Pointwise Topology

namespace YangMillsGlobal

section Pairing

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

private theorem pairKernel_eq_sum_of_matrix_entries (u : TestDual Y) (K : Torus2 → Y →L[ℝ] Y)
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

/-- Internal (R-028 (2), the frozen pairing of a function-represented datum; used for
L14155 with a continuous datum). If `u` is represented by a continuous `f` and the kernel `K` is
smooth, then `pairKernel u K = ∫_y K(y) f(y) dy`. Route: `pairKernel_eq_sum_matrixTests`,
`IsRepresentedBy` on each matrix test, `ContinuousLinearMap.integral_comp_comm` for the inner
products, and the basis expansion `K(y) f(y) = Σ_{a,b} ⟨e_b, K(y) e_a⟩⟨f(y), e_a⟩ e_b`
(`OrthonormalBasis.sum_repr'`). -/
theorem pairKernel_eq_integral_of_isRepresentedBy {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] {u : TestDual Y} {f : Torus2 → Y}
    (hu : IsRepresentedBy u f) (hf : Continuous f) {K : Torus2 → Y →L[ℝ] Y}
    (hK : ContDiff ℝ (⊤ : ℕ∞) (K ∘ torusProj)) :
    pairKernel u K = ∫ y, K y (f y) := by
  classical
  let I := Fin (Module.finrank ℝ Y)
  let e := stdOrthonormalBasis ℝ Y
  let L (i : I) := innerSL ℝ (e i)
  let φ (i j : I) : testFunctions :=
    ⟨fun y => L j (K y (e i)),
      ((L j).comp (ContinuousLinearMap.apply ℝ Y (e i))).contDiff.comp hK⟩
  have hScalar (i j : I) : inner ℝ (u (φ i j)) (e i) =
      ∫ y, (φ i j : Torus2 → ℝ) y * L i (f y) := by
    rw [real_inner_comm, hu (φ i j)]
    change L i (∫ y, (φ i j : Torus2 → ℝ) y • f y) = _
    have hI := integrable_testFunction_smul (φ i j) (integrable_of_continuous_torus hf)
    rw [← (L i).integral_comp_comm hI]
    simp only [map_smul, smul_eq_mul]
  have hCont (i j : I) : Continuous (fun y => ((φ i j : Torus2 → ℝ) y * L i (f y)) • e j) :=
    ((continuous_testFunction (φ i j)).mul ((L i).continuous.comp hf)).smul continuous_const
  rw [pairKernel_eq_sum_of_matrix_entries u K φ (fun _ _ => rfl)]
  change (∑ i : I, ∑ j : I, inner ℝ (u (φ i j)) (e i) • e j) = _
  calc
    _ = ∑ i : I, ∫ y, ∑ j : I, ((φ i j : Torus2 → ℝ) y * L i (f y)) • e j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ (fun j _ => integrable_of_continuous_torus (hCont i j))]
      exact Finset.sum_congr rfl fun j _ => by rw [hScalar, integral_smul_const]
    _ = _ := by
      rw [← integral_finsetSum _ (fun i _ =>
        integrable_finsetSum _ fun j _ => integrable_of_continuous_torus (hCont i j))]
      apply integral_congr_ae
      filter_upwards with y
      conv_rhs => rw [← e.sum_repr' (f y), map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, ← e.sum_repr' (K y (e i)), Finset.smul_sum]
      simp only [smul_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (L j (K y (e i)) * L i (f y)) • e j = (L i (f y) * L j (K y (e i))) • e j
      rw [mul_comm]

/-- Spatial derivatives of a smooth lift vary jointly continuously on a closed slab. -/
private theorem continuousOn_pairingSlice_iteratedFDeriv {f : ℝ → Torus2 → ℝ}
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
private theorem continuousOn_cNorm_pairingSlice {f : ℝ → Torus2 → ℝ} {a b : ℝ} (hab : a < b)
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
    continuous_torusLift_slab ((continuousOn_pairingSlice_iteratedFDeriv hab hf j).congr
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
private theorem tendsto_pairKernel_of_negHolderTrace {κ r₀ : ℝ}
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
      ((continuousOn_cNorm_pairingSlice hr₀ (hφ i j) 6) 0 h0).mono_left hFilter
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
      · have h := ((continuousOn_cNorm_pairingSlice (f := fun r y => φ i j r y - φ i j 0 y)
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
  rw [pairKernel_eq_sum_of_matrix_entries u₀ (K 0) (ψ 0) (hψ 0 h0)]
  refine hSum.congr' ?_
  filter_upwards [hNear] with r hr
  exact (pairKernel_eq_sum_of_matrix_entries (U r) (K r) (ψ r) (hψ r hr)).symm

/-- A positive-time kernel representation passes to the negative Hölder initial trace. -/
private theorem apply_eq_pairKernel_of_negHolderTrace {κ r₀ b : ℝ}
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
  have hPair := tendsto_pairKernel_of_negHolderTrace hκ hκ₂ hr₀ hK huDist hApprox
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
    (by simpa only [zero_add] using hErr.add hPair) ?_
  filter_upwards [hNear] with r hr
  have hKs := contDiff_torusLift_slice hK (Ioc_subset_Icc_self hr)
  have hKc := continuous_of_continuous_comp_torusProj hKs.continuous
  rw [hEq r hr, pairKernel_eq_integral_of_isRepresentedBy (hRepF (n r)) (c (n r)).continuous hKs]
  simp only [ContinuousMap.sub_apply, map_sub]
  rw [integral_sub (integrable_of_continuous_torus (hKc.clm_apply (v r).continuous))
    (integrable_of_continuous_torus (hKc.clm_apply (c (n r)).continuous)), sub_add_cancel]

end Pairing

section ShiftedFieldPropagation

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem pairing_shiftYMFlow_closed (S : YMHSetting n 𝔤 V) {a s t : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc s t) B) (hsa : s ≤ a) :
    IsYMFlowOn S (Icc 0 (t - a)) (fun τ => B (a + τ)) := by
  refine ⟨hB.1.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contDiffOn
    (fun _ hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩), ?_⟩
  intro τ hτ x
  rw [interior_Icc] at hτ
  have hτ' : a + τ ∈ interior (Icc s t) := by
    rw [interior_Icc]
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  simpa only [Function.comp_def, one_smul] using
    (hB.2 (a + τ) hτ' x).scomp τ ((hasDerivAt_id τ).const_add a)

/-- Internal (L6229–6243 `notation:linear-propagation` with L12454, L14155; Q4: the frozen
propagator `e^{sΔ^F_{B(σ)}} u₀` is the pairing of `u₀` with the slab kernel). Let `B` be a
Yang–Mills flow on `[a, a + 2]`, `q` the kernel of `B(a + ·)`, `a < σ < t ≤ a + 2`, and `v` the
frozen propagation of a datum `u₀` along `B(σ + ·)` on `(0, a + 2 − σ]`. Then
`v(t − σ, x) = ⟨u₀, q(σ − a, ·; t − a, x)⟩` (frozen `pairKernel`; no junk: `σ − a > 0`, so the
entries are test functions). Route: (1) the translate `q(· + σ − a, ·; · + σ − a, ·)` is a kernel
of `B(σ + ·)` on `(0, a + 2 − σ]` (`IsFundamentalSolOn` is translation invariant; uniqueness by
`existsUnique_isCovHeatKernelCurv`, background by `IsYMFlowOn.comp_const_add`/`.mono`);
(2) for `0 < r < t − σ`, `covariantCurvature_variationOfConstants` with `G = 0` gives
`v(t − σ, x) = ∫_y q(σ + r − a, y; t − a, x) v(r, y) dy` (continuity of `r ↦ v r` in
`C(𝕋², ·)` from `hv.1`, as in `exists_classical_curvatureField_norm_deriv`);
(3) this is `pairKernel (w r) (q(σ + r − a, ·; t − a, x))` (previous lemma, `w` from `hv.2.1`);
(4) `r ↓ 0`: `negHolderNorm (−κ) (w r − u₀) → 0` and the matrix tests converge in `cNorm 6`
(joint smoothness `hq.1` at source time `σ − a > 0`), so
`norm_apply_le_negHolderNorm_mul_cNorm` (needs `κ ≤ 2`) and
`negHolderNorm_add_le_of_isDistribution` give the limit.
The proof applies variation of constants directly on the original slab to the translated path. -/
theorem IsCovHeatPropagationCurv.apply_eq_pairKernel_shift (S : YMHSetting n 𝔤 V) {a : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a (a + 2)) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q) {κ : ℝ} (hκ : 0 < κ)
    (hκ₂ : κ ≤ 2) {σ t : ℝ} (haσ : a < σ) (hσt : σ < t) (ht : t ≤ a + 2)
    {u₀ : TestDual (OneFormVal 𝔤)} {v : ℝ → Torus2 → OneFormVal 𝔤}
    (hv : IsCovHeatPropagationCurv S S.bracket κ (a + 2 - σ) (fun τ => B (σ + τ)) u₀ v)
    (x : Torus2) :
    v (t - σ) x = pairKernel u₀ (fun y => q (σ - a) y (t - a) x) := by
  let T := a + 2 - σ
  let b := t - σ
  let d := σ - a
  let r₀ := b / 2
  have hb : 0 < b := sub_pos.mpr hσt
  have hbT : b ≤ T := sub_le_sub_right ht _
  have hd : 0 < d := sub_pos.mpr haσ
  have hr₀ : 0 < r₀ := half_pos hb
  have hr₀b : r₀ < b := half_lt_self hb
  have hEnd : t - a ≤ 2 := by linarith
  have hShift : IsYMFlowOn S (Icc 0 T) (fun τ => B (σ + τ)) :=
    pairing_shiftYMFlow_closed S hB haσ.le
  have hSlab : IsYMFlowOn S (Icc 0 2) (fun τ => B (a + τ)) := by
    simpa only [add_sub_cancel_left] using pairing_shiftYMFlow_closed S hB le_rfl
  obtain ⟨Vc, hVc, hVval, hV₂, hVD⟩ := exists_classical_curvatureField_norm_deriv S hShift hv.1
  obtain ⟨w, hw, hw₀, hRep⟩ := hv.2.1
  let K (r : ℝ) (y : Torus2) := q (d + r) y (t - a) x
  have hK : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => K p.1 (torusProj p.2))
      (Icc 0 r₀ ×ˢ univ) := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    refine hq.1.comp ((contDiff_const.add contDiff_fst).prodMk
      (contDiff_snd.prodMk (contDiff_const.prodMk contDiff_const))).contDiffOn ?_
    intro p hp
    have hp₀ : 0 ≤ p.1 := hp.1.1
    have hp₁ : p.1 ≤ r₀ := hp.1.2
    have hdb : d + b = t - a := by dsimp [d, b]; ring
    exact ⟨by linarith, by linarith, hEnd⟩
  have hSub : Ioc (0 : ℝ) r₀ ⊆ Ioc 0 T := Ioc_subset_Ioc_right (hr₀b.le.trans hbT)
  have hSub' : Icc (0 : ℝ) r₀ ⊆ Icc 0 T := Icc_subset_Icc_right (hr₀b.le.trans hbT)
  have hw' : IsContNegHolderOn (-κ) (Icc 0 r₀) w :=
    ⟨fun r hr => hw.1 r (hSub' hr),
      fun r hr => (hw.2 r (hSub' hr)).mono_left (nhdsWithin_mono r hSub')⟩
  have hRep' (r : ℝ) (hr : r ∈ Ioc 0 r₀) : IsRepresentedBy (w r) (Vc r) := by
    rw [show (Vc r : Torus2 → OneFormVal 𝔤) = v r from funext (hVval r (hSub hr))]
    exact hRep r (hSub hr)
  have hEq (r : ℝ) (hr : r ∈ Ioc 0 r₀) : Vc b x = ∫ y, K r y (Vc r y) := by
    have hrb : r < b := hr.2.trans_lt hr₀b
    have hStart : 0 < d + r := add_pos hd hr.1
    have hWindow : d + r < t - a := by dsimp [d, b] at *; linarith
    have hTarget : t - a - d = b := by dsimp [d, b]; ring
    let u (s : ℝ) := Vc (s - d)
    have hTime : MapsTo (fun s : ℝ => s - d) (Icc (d + r) (t - a)) (Ioc 0 T) := by
      intro s hs
      exact ⟨by linarith [hs.1, hr.1], by linarith [hs.2]⟩
    have hu : ContinuousOn u (Icc (d + r) (t - a)) :=
      hVc.comp (continuous_id.sub continuous_const).continuousOn hTime
    have hPDE (s : ℝ) (hs : s ∈ Ioo (d + r) (t - a)) :
        ∃ P : C(Torus2, OneFormVal 𝔤), HasDerivAt u (P + 0) s ∧
          ∀ y, P y = covLapCurv S S.bracket (B (a + s)) (u s) y := by
      have hs' : s - d ∈ Ioo 0 T := ⟨by linarith [hs.1, hr.1], by linarith [hs.2]⟩
      obtain ⟨P, hP, hVal⟩ := hVD (s - d) hs'
      rw [show σ + (s - d) = a + s by dsimp [d]; ring] at hVal
      exact ⟨P, by simpa only [add_zero] using hP.comp_sub_const s d, hVal⟩
    have h := covariantCurvature_variationOfConstants S S.bracket S.inner_bracket_left
      hStart hWindow hEnd hSlab hq u 0 hu continuousOn_const
      (fun s hs => hV₂ (s - d) (hTime (Ioo_subset_Icc_self hs))) hPDE x
    simpa only [u, K, Pi.zero_apply, ContinuousMap.zero_apply, map_zero, integral_zero,
      intervalIntegral.integral_zero, add_zero, hTarget, add_sub_cancel_left] using h
  have hPair := apply_eq_pairKernel_of_negHolderTrace hκ hκ₂ hr₀ hK hw' hw₀ hRep' x hEq
  rw [hVval b ⟨hb, hbT⟩] at hPair
  simpa only [K, add_zero] using hPair

end ShiftedFieldPropagation

/-! ## The closed source slice of `𝔮_B` and the frozen propagator (generic flow on `[0, T]`) -/

section SourceSlice

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem sourceSlice_isYMFlowOn_Ioc (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B) :
    IsYMFlowOn S (Ioc 0 T) B :=
  ⟨hB.1.mono (prod_mono Ioc_subset_Icc_self Subset.rfl),
    fun r hr => hB.2 r (interior_mono Ioc_subset_Icc_self hr)⟩

private theorem sourceSlice_integral_curvature_mono_left (S : YMHSetting n 𝔤 V)
    {a s t : ℝ} (has : a ≤ s) (hst : s < t) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a t ×ˢ univ)) :
    (∫ r in s..t, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) ≤
      ∫ r in a..t, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖ := by
  have hc : Continuous (fun p : Icc a t × Torus2 => curvature S (B p.1) p.2 0 1) :=
    continuous_torusLift_slab (f := fun r z => curvature S (B r) z 0 1)
      (Proofs.contDiffOn_curvature_torusLift S (has.trans_lt hst) (m := 0)
        (by simpa only [zero_add] using hB) 0 1).continuousOn
  let F : C(Icc a t × Torus2, 𝔤) := ⟨_, hc⟩
  have hnorm (r : Icc a t) : ‖F.curry r‖ = ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖ :=
    ContinuousMap.norm_eq_iSup_norm (F.curry r)
  have hcont : ContinuousOn (fun r => ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) (Icc a t) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact F.curry.continuous.norm.congr hnorm
  refine intervalIntegral.integral_mono_interval has hst.le le_rfl ?_
    (hcont.intervalIntegrable_of_Icc (has.trans hst.le))
  refine (ae_restrict_mem measurableSet_Ioc).mono fun r hr => ?_
  change 0 ≤ ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
  simpa only [hnorm ⟨r, Ioc_subset_Icc_self hr⟩] using
    norm_nonneg (F.curry ⟨r, Ioc_subset_Icc_self hr⟩)

private theorem sourceSlice_exists_flatKernel_bound {l u : ℝ} (hl : 0 < l) :
    ∃ D : ℝ, 0 < D ∧ ∀ d ∈ Icc l u, ∀ z : Torus2, torusHeatKernel d z ≤ D := by
  obtain ⟨M, _, hM⟩ := exists_bound_torusLift_slab
    (contDiffOn_torusHeatKernel_lift.continuousOn.mono
      (prod_mono (fun _ hd => hl.trans_le hd.1) Subset.rfl :
        Icc l u ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioi 0 ×ˢ univ))
  exact ⟨max 1 M, zero_lt_one.trans_le (le_max_left _ _), fun d hd z =>
    (le_abs_self _).trans ((hM d hd z).trans (le_max_right _ _))⟩

private theorem sourceSlice_eventually_mem_Ioo {a : ℝ} (ha : 0 < a) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo 0 a := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha)]
    with r hr hra
  exact ⟨hr, hra⟩

omit [FiniteDimensional ℝ 𝔤] in
private theorem sourceSlice_tendsto_of_extension {a b : ℝ} (ha : 0 < a)
    {K : ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hK : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => K p.1 (torusProj p.2))
      (Icc 0 a ×ˢ univ))
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤} {x : Torus2}
    (heq : ∀ r ∈ Ioc 0 a, ∀ z, K r z = q r z b x) (z : Torus2) :
    Tendsto (fun r => q r z b x) (𝓝[>] 0) (𝓝 (K 0 z)) := by
  obtain ⟨ζ, rfl⟩ := torusProj_surjective z
  have hc : ContinuousOn (fun r => K r (torusProj ζ)) (Icc 0 a) :=
    hK.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hr => ⟨hr, mem_univ _⟩)
  have hNear := sourceSlice_eventually_mem_Ioo ha
  have hFilter : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 a] 0 :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (hNear.mono fun _ hr => Ioo_subset_Icc_self hr))
  refine ((hc 0 ⟨le_rfl, ha.le⟩).mono_left hFilter).congr' ?_
  exact hNear.mono fun r hr => heq r ⟨hr.1, hr.2.le⟩ _

private theorem sourceSlice_norm_le_flatKernel (S : YMHSetting n 𝔤 V) {T r b : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (hr : 0 < r) (hrb : r < b) (hbT : b ≤ T)
    (x z : Torus2) :
    ‖q r z b x‖ ≤ Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
        ∫ s in (0 : ℝ)..b, ⨆ w : Torus2, ‖curvature S (B s) w 0 1‖) *
      torusHeatKernel (b - r) (x - z) := by
  have hSmooth : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc 0 b ×ˢ univ) :=
    (hB.1.mono (prod_mono_left (Icc_subset_Icc_right hbT))).of_le (by simp)
  have hI := sourceSlice_integral_curvature_mono_left S hr.le hrb hSmooth
  refine (Proofs.norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel S
    (sourceSlice_isYMFlowOn_Ioc S hB) hq hr hrb hbT z x).trans ?_
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hI (by positivity)))
    (torusHeatKernel_pos (sub_pos.mpr hrb) _).le

private theorem sourceSlice_continuous_kernel_spatial {S : YMHSetting n 𝔤 V}
    {T r b : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (hr : 0 < r) (hrb : r < b) (hbT : b ≤ T) :
    Continuous (fun p : Torus2 × Torus2 => q r p.1 b p.2) := by
  apply (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
  exact continuousOn_univ.mp (hq.1.continuousOn.comp
    (continuous_const.prodMk (continuous_fst.prodMk
      (continuous_const.prodMk continuous_snd))).continuousOn
    (fun _ _ => ⟨hr, hrb, hbT⟩))

/-- Internal (L12433–12434, L12438: the factor `𝔮_{B⁺}(σ, z; t, x)` at source time exactly `σ`;
here for a flow on `[0, T]`, source time `0`). For a Yang–Mills flow `B` on `[0, T]`, its kernel
`q`, `0 < b ≤ T` and `x`, there is `K : 𝕋² → End` smooth on the lift with
`q(r, z; b, x) → K(z)` as `r ↓ 0` for every `z`. Route: `exists_curvatureKernel_closed_source_slice`
(PR #287; `act = S.bracket`, `hSkew = S.inner_bracket_left`, slice `a' = b / 2`, background
smoothness `hB.1.mono`) gives `K'` smooth on `Icc 0 (b / 2) ×ˢ univ` equal to `q` on
`Ioc 0 (b / 2)`; take `K z = K'(0, z)` (`ContDiffOn.comp_contDiff` with `ζ ↦ (0, ζ)`), the limit by
continuity within the closed slab. -/
theorem exists_tendsto_isCovHeatKernelCurv_sourceSlice (S : YMHSetting n 𝔤 V) {T b : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (hb : 0 < b) (hbT : b ≤ T) (x : Torus2) :
    ∃ K : Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤, ContDiff ℝ (⊤ : ℕ∞) (K ∘ torusProj) ∧
      ∀ z, Tendsto (fun r => q r z b x) (𝓝[>] 0) (𝓝 (K z)) := by
  have ha : 0 < b / 2 := half_pos hb
  obtain ⟨K, hK, hEq⟩ := exists_curvatureKernel_closed_source_slice S S.bracket
    S.inner_bracket_left ha (half_lt_self hb) hbT
    (hB.1.mono (prod_mono_left (Icc_subset_Icc_right hbT))) hq x
  exact ⟨K 0, contDiff_torusLift_slice hK ⟨le_rfl, ha.le⟩,
    sourceSlice_tendsto_of_extension ha hK hEq⟩

/-- Internal (L12433–12434, the Gaussian bound at the closed source face; the lead's route on
#107). The limit `K₀` of `q(r, z; b, x)` as `r ↓ 0` satisfies
`‖K₀‖ ≤ exp(2‖[·,·]‖ ∫_0^b sup|F_B|) p(b, x − z)`. Route: `le_of_tendsto` of
`Proofs.norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel` (needs `IsYMFlowOn S (Ioc 0 T) B`,
as `isYMFlowOn_Ioc_of_Icc`), with `∫_r^b sup|F| ≤ ∫_0^b sup|F|`
(as `intervalIntegral_iSup_curvature_norm_mono_left`) and continuity of `r ↦ p(b − r, x − z)` at
`0` (`contDiffOn_torusHeatKernel_lift`). Both cited helpers live in
`Stochastic/RefinedFluctuations`, which the `Heat` layer cannot import: re-prove them privately
in this file. -/
theorem norm_le_of_tendsto_isCovHeatKernelCurv_sourceSlice (S : YMHSetting n 𝔤 V) {T b : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (hb : 0 < b) (hbT : b ≤ T) {x z : Torus2}
    {K₀ : OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hK : Tendsto (fun r => q r z b x) (𝓝[>] 0) (𝓝 K₀)) :
    ‖K₀‖ ≤ Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
        ∫ r in (0 : ℝ)..b, ⨆ w : Torus2, ‖curvature S (B r) w 0 1‖) *
      torusHeatKernel b (x - z) := by
  obtain ⟨ζ, hζ⟩ := torusProj_surjective (x - z)
  have hFlat : ContinuousAt (fun d : ℝ => torusHeatKernel d (x - z)) b := by
    rw [← hζ]
    refine (contDiffOn_torusHeatKernel_lift.continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hd => ⟨hd, mem_univ _⟩) b hb).continuousAt (Ioi_mem_nhds hb)
  have hLag : Tendsto (fun r : ℝ => b - r) (𝓝[>] 0) (𝓝 b) := by
    have hc : ContinuousAt (fun r : ℝ => b - r) 0 :=
      continuousAt_const.sub continuousAt_id
    simpa only [sub_zero] using hc.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hNorm := Tendsto.norm (E := OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) hK
  refine le_of_tendsto_of_tendsto hNorm ((hFlat.tendsto.comp hLag).const_mul _) ?_
  exact (sourceSlice_eventually_mem_Ioo hb).mono fun r hr =>
    sourceSlice_norm_le_flatKernel S hB hq hr.1 hr.2 hbT x z

/-- Internal (L12433–12434, L12438: the semigroup property through a positive time `m` for the
source-face slice). If `K b x z` is the source-face slice of `q` for every `b ∈ (0, T]`, then for
`0 < m < b ≤ T`, `K b x z = ∫_w q(m, w; b, x) ∘ K m w z`. Route:
`Proofs.isCovHeatKernelCurv_bracket_comp` at source `r ∈ (0, m)` and `r ↓ 0` under the integral
(dominated convergence: `w ↦ q(m, w; b, x)`
continuous, `‖q(r, z; m, w)‖ ≤ exp(…) p(m − r, w − z)` bounded for `r ≤ m / 2`). -/
theorem eq_integral_comp_of_tendsto_isCovHeatKernelCurv_sourceSlice (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {K : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hK : ∀ b ∈ Ioc 0 T, ∀ x z, Tendsto (fun r => q r z b x) (𝓝[>] 0) (𝓝 (K b x z)))
    {m b : ℝ} (hm : 0 < m) (hmb : m < b) (hbT : b ≤ T) (x z : Torus2) :
    K b x z = ∫ w, (q m w b x).comp (K m w z) := by
  have hmT := hmb.le.trans hbT
  have hqm := sourceSlice_continuous_kernel_spatial hq hm hmb hbT
  have hRow : Continuous (fun w => q m w b x) :=
    hqm.comp (continuous_id.prodMk continuous_const)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun w => q m w b x) hRow.continuousOn
  obtain ⟨D, _, hD⟩ := sourceSlice_exists_flatKernel_bound (u := m) (half_pos hm)
  let A := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
    ∫ r in (0 : ℝ)..m, ⨆ w : Torus2, ‖curvature S (B r) w 0 1‖)
  have hNear := sourceSlice_eventually_mem_Ioo (half_pos hm)
  have hLim : Tendsto (fun r => ∫ w, (q m w b x).comp (q r z m w)) (𝓝[>] 0)
      (𝓝 (∫ w, (q m w b x).comp (K m w z))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C * (A * D))
      ?_ ?_ (integrable_const _) ?_
    · filter_upwards [hNear] with r hr
      have hCol : Continuous (fun w => q r z m w) :=
        (sourceSlice_continuous_kernel_spatial hq hr.1 (hr.2.trans (half_lt_self hm)) hmT).comp
          (continuous_const.prodMk continuous_id)
      exact (hRow.clm_comp hCol).aestronglyMeasurable
    · filter_upwards [hNear] with r hr
      refine ae_of_all _ fun w => (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have hQ := hC w (mem_univ _)
      refine mul_le_mul hQ ?_ (norm_nonneg _) ((norm_nonneg _).trans hQ)
      exact (sourceSlice_norm_le_flatKernel S hB hq hr.1
        (hr.2.trans (half_lt_self hm)) hmT w z).trans
        (mul_le_mul_of_nonneg_left (hD (m - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩ (w - z))
          (Real.exp_pos _).le)
    · exact ae_of_all _ fun w =>
        ((ContinuousLinearMap.compL ℝ _ _ _ (q m w b x)).continuous.tendsto _).comp
          (hK m ⟨hm, hmT⟩ w z)
  refine tendsto_nhds_unique_of_eventuallyEq (hK b ⟨hm.trans hmb, hbT⟩ x z) hLim ?_
  exact hNear.mono fun r hr =>
    Proofs.isCovHeatKernelCurv_bracket_comp S (sourceSlice_isYMFlowOn_Ioc S hB) hq hr.1
      (hr.2.trans (half_lt_self hm)) hmb hbT z x

private theorem sourceSlice_stronglyMeasurable_of_tendsto {E : Type*} [NormedAddCommGroup E]
    {a : ℝ} (ha : 0 < a) {F : ℝ → Torus2 → E} {f : Torus2 → E}
    (hF : ∀ r ∈ Ioo 0 a, Continuous (F r))
    (hf : ∀ w, Tendsto (fun r => F r w) (𝓝[>] 0) (𝓝 (f w))) :
    StronglyMeasurable f := by
  classical
  have : TopologicalSpace.PseudoMetrizableSpace E :=
    @UniformSpace.pseudoMetrizableSpace E PseudoMetricSpace.toUniformSpace
      Metric.uniformity_basis_dist_inv_nat_succ.isCountablyGenerated
  -- The truncation gives measurable functions at every index of the filter.
  let G (r : ℝ) := if r ∈ Ioo 0 a then F r else fun _ => 0
  refine stronglyMeasurable_of_tendsto (𝓝[>] 0) (f := G) (fun r => ?_)
    (tendsto_pi_nhds.mpr fun w => ?_)
  · by_cases hr : r ∈ Ioo 0 a
    · simpa only [G, ite_eq_left hr] using (hF r hr).stronglyMeasurable
    · simpa only [G, ite_eq_right hr] using (stronglyMeasurable_const (b := (0 : E)))
  · refine (hf w).congr' ((sourceSlice_eventually_mem_Ioo ha).mono fun r hr => ?_)
    simp only [G, ite_eq_left hr]

/-- Internal (L12433–12434; joint continuity of the source-face slice in `(x, z)`). For
`0 < b ≤ T`, `(x, z) ↦ K b x z` is continuous. Route: the previous lemma at `m = b / 2`;
dominated convergence (`q(m, ·; b, ·)` jointly continuous on the compact `𝕋² × 𝕋²` by `hq.1`;
`K m w ·` continuous by the first lemma and `tendsto_nhds_unique`; uniform bound by the
second lemma and a compactness bound of `p(m, ·)`, as the private
`exists_torusHeatKernel_bound_of_pos_lag` in `Stochastic/ShiftedFieldKernels`, re-proved
privately in this file since the `Heat` layer cannot import it). -/
theorem continuous_of_tendsto_isCovHeatKernelCurv_sourceSlice (S : YMHSetting n 𝔤 V) {T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {K : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hK : ∀ b ∈ Ioc 0 T, ∀ x z, Tendsto (fun r => q r z b x) (𝓝[>] 0) (𝓝 (K b x z)))
    {b : ℝ} (hb : 0 < b) (hbT : b ≤ T) :
    Continuous (fun p : Torus2 × Torus2 => K b p.1 p.2) := by
  let m := b / 2
  have hm : 0 < m := half_pos hb
  have hmb : m < b := half_lt_self hb
  have hmT := hmb.le.trans hbT
  have hqm := sourceSlice_continuous_kernel_spatial hq hm hmb hbT
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun p : Torus2 × Torus2 => q m p.1 b p.2) hqm.continuousOn
  obtain ⟨D, _, hD⟩ := sourceSlice_exists_flatKernel_bound (u := m) hm
  let A := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
    ∫ r in (0 : ℝ)..m, ⨆ w : Torus2, ‖curvature S (B r) w 0 1‖)
  have hKcont (w : Torus2) : Continuous (K m w) := by
    obtain ⟨L, hL, hLim⟩ := exists_tendsto_isCovHeatKernelCurv_sourceSlice S hB hq hm hmT w
    exact (continuous_of_continuous_comp_torusProj hL.continuous).congr fun z =>
      tendsto_nhds_unique (hLim z) (hK m ⟨hm, hmT⟩ w z)
  let F (p : Torus2 × Torus2) (w : Torus2) := (q m w b p.1).comp (K m w p.2)
  have hMeas (p : Torus2 × Torus2) : AEStronglyMeasurable (F p) volume := by
    have hRow : Continuous (fun w => q m w b p.1) :=
      hqm.comp (continuous_id.prodMk continuous_const)
    refine (sourceSlice_stronglyMeasurable_of_tendsto hm
      (F := fun r w => (q m w b p.1).comp (q r p.2 m w)) (f := F p) ?_ ?_).aestronglyMeasurable
    · intro r hr
      exact hRow.clm_comp
        ((sourceSlice_continuous_kernel_spatial hq hr.1 hr.2 hmT).comp
          (continuous_const.prodMk continuous_id))
    · intro w
      exact ((ContinuousLinearMap.compL ℝ _ _ _ (q m w b p.1)).continuous.tendsto _).comp
        (hK m ⟨hm, hmT⟩ w p.2)
  refine Continuous.congr (f := fun p => ∫ w, F p w) ?_ fun p =>
    (eq_integral_comp_of_tendsto_isCovHeatKernelCurv_sourceSlice S hB hq hK hm hmb hbT p.1 p.2).symm
  refine continuous_iff_continuousAt.mpr fun p => ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C * (A * D))
    (.of_forall hMeas) (.of_forall fun p' => ae_of_all _ fun w => ?_)
    (integrable_const _) (ae_of_all _ fun w => ?_)
  · change ‖(q m w b p'.1).comp (K m w p'.2)‖ ≤ C * (A * D)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hQ := hC (w, p'.1) (mem_univ _)
    refine mul_le_mul hQ ?_ (norm_nonneg _) ((norm_nonneg _).trans hQ)
    exact (norm_le_of_tendsto_isCovHeatKernelCurv_sourceSlice S hB hq hm hmT
      (hK m ⟨hm, hmT⟩ w p'.2)).trans
      (mul_le_mul_of_nonneg_left (hD m ⟨le_rfl, le_rfl⟩ (w - p'.2)) (Real.exp_pos _).le)
  · have hRow : Continuous (fun x => q m w b x) :=
      hqm.comp (continuous_const.prodMk continuous_id)
    exact ((hRow.comp continuous_fst).clm_comp ((hKcont w).comp continuous_snd)).tendsto p

/-- Internal (L6229–6243 `notation:linear-propagation`, L13967–13983 and Q2: the frozen propagator
of a general `𝒞^{−κ}` datum is the pairing with the source-face kernel; used by §11 when the
incoming field is propagated from a jump time). Let `v` be the frozen propagation
`e^{sΔ^F_{B(0)}} u₀` along `B` on `(0, T]`, `0 < κ ≤ 2`, `0 < b ≤ T`, and `K(z)` the source-face
slice of `q(·, z; b, x)`. Then `v(b, x) = pairKernel u₀ K`. Route: the private core shared with
`IsCovHeatPropagationCurv.apply_eq_pairKernel_shift` (if `v b x = ∫ K'(r)(v r)` for small `r > 0`
with `K'` smooth on `Icc 0 a' ×ˢ univ`, then `v b x = pairKernel u₀ (K' 0)`), applied with the
closed-slice extension `K'` of `exists_curvatureKernel_closed_source_slice` and
`IsCovHeatPropagationCurv.eq_kernelIntegral_of_pos` (`hB` restricted to `Ioc 0 T`); then
`K = K' 0` by `tendsto_nhds_unique`. -/
theorem IsCovHeatPropagationCurv.apply_eq_pairKernel_sourceSlice {S : YMHSetting n 𝔤 V}
    {κ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (hκ : 0 < κ) (hκ₂ : κ ≤ 2)
    {u₀ : TestDual (OneFormVal 𝔤)} {v : ℝ → Torus2 → OneFormVal 𝔤}
    (hv : IsCovHeatPropagationCurv S S.bracket κ T B u₀ v) {b : ℝ} (hb : 0 < b) (hbT : b ≤ T)
    {x : Torus2} {K : Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hK : ∀ z, Tendsto (fun r => q r z b x) (𝓝[>] 0) (𝓝 (K z))) :
    v b x = pairKernel u₀ K := by
  have ha : 0 < b / 2 := half_pos hb
  have hab : b / 2 < b := half_lt_self hb
  obtain ⟨L, hL, hEq⟩ := exists_curvatureKernel_closed_source_slice S S.bracket
    S.inner_bracket_left ha hab hbT (hB.1.mono (prod_mono_left (Icc_subset_Icc_right hbT))) hq x
  have hKL : K = L 0 := funext fun z =>
    tendsto_nhds_unique (hK z) (sourceSlice_tendsto_of_extension ha hL hEq z)
  obtain ⟨Vc, _, hVal, _, _⟩ := exists_classical_curvatureField_norm_deriv S hB hv.1
  obtain ⟨w, hw, hw₀, hRep⟩ := hv.2.1
  have hSub : Icc (0 : ℝ) (b / 2) ⊆ Icc 0 T := Icc_subset_Icc_right (hab.le.trans hbT)
  have hw' : IsContNegHolderOn (-κ) (Icc 0 (b / 2)) w :=
    ⟨fun r hr => hw.1 r (hSub hr),
      fun r hr => (hw.2 r (hSub hr)).mono_left (nhdsWithin_mono r hSub)⟩
  have hMem (r : ℝ) (hr : r ∈ Ioc 0 (b / 2)) : r ∈ Ioc 0 T :=
    ⟨hr.1, hr.2.trans (hab.le.trans hbT)⟩
  have hRep' (r : ℝ) (hr : r ∈ Ioc 0 (b / 2)) : IsRepresentedBy (w r) (Vc r) := by
    rw [show (Vc r : Torus2 → OneFormVal 𝔤) = v r from funext (hVal r (hMem r hr))]
    exact hRep r (hMem r hr)
  have hEq' (r : ℝ) (hr : r ∈ Ioc 0 (b / 2)) : Vc b x = ∫ z, L r z (Vc r z) := by
    simp only [hVal b ⟨hb, hbT⟩, hVal r (hMem r hr), hEq r hr]
    exact IsCovHeatPropagationCurv.eq_kernelIntegral_of_pos (sourceSlice_isYMFlowOn_Ioc S hB)
      hq hv hr.1
      (hr.2.trans_lt hab) hbT x
  rw [hKL, ← hVal b ⟨hb, hbT⟩]
  exact apply_eq_pairKernel_of_negHolderTrace hκ hκ₂ ha hL hw' hw₀ hRep' x hEq'

/-- Internal (L6229–6243 `notation:linear-propagation`, L12454 and Q2: the frozen propagator of a
function datum is the pairing with the source-face kernel). Let `v` be the frozen propagation
`e^{sΔ^F_{B(0)}} u₀` along `B` on `(0, T]`, with `u₀` represented by a continuous `f`, `0 < κ ≤ 2`,
`0 < b ≤ T`, and `K(z)` the source-face slice of `q(·, z; b, x)`. Then `v(b, x) = ∫_z K(z) f(z)`.
Route: `IsCovHeatPropagationCurv.eq_kernelIntegral_of_pos` (`hB` restricted to `Ioc 0 T`) gives
`v(b, x) = ∫ q(r, z; b, x) v(r, z)` for `0 < r < b`; write `q(r, ·; b, x) = K'(r, ·)` with the
closed-slice extension `K'` of `exists_curvatureKernel_closed_source_slice` (PR #287); split
`∫ K'(r)(v(r) − f) + ∫ K'(r) f`; the first tends to `0` by
`tendsto_integral_apply_of_negHolderTrace` (PR #287) with `u r = v r − f`, `U r = w r − u₀`
(`w` from `hv.2.1`; `IsContNegHolderOn` at `0`
and `w 0 = u₀`), the second to `∫ K'(0) f = ∫ K f` by dominated convergence and
`tendsto_nhds_unique`.
The proof uses the source-face pairing identity and the integral formula for represented data. -/
theorem IsCovHeatPropagationCurv.apply_eq_integral_sourceSlice {S : YMHSetting n 𝔤 V}
    {κ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (hκ : 0 < κ) (hκ₂ : κ ≤ 2)
    {u₀ : TestDual (OneFormVal 𝔤)} {f : Torus2 → OneFormVal 𝔤} (hu₀ : IsRepresentedBy u₀ f)
    (hf : Continuous f) {v : ℝ → Torus2 → OneFormVal 𝔤}
    (hv : IsCovHeatPropagationCurv S S.bracket κ T B u₀ v) {b : ℝ} (hb : 0 < b) (hbT : b ≤ T)
    {x : Torus2} {K : Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hK : ∀ z, Tendsto (fun r => q r z b x) (𝓝[>] 0) (𝓝 (K z))) :
    v b x = ∫ z, K z (f z) := by
  obtain ⟨L, hL, hLim⟩ := exists_tendsto_isCovHeatKernelCurv_sourceSlice S hB hq hb hbT x
  have hKL : K = L := funext fun z => tendsto_nhds_unique (hK z) (hLim z)
  exact (IsCovHeatPropagationCurv.apply_eq_pairKernel_sourceSlice hB hq hκ hκ₂ hv hb hbT hK).trans
    (pairKernel_eq_integral_of_isRepresentedBy hu₀ hf (hKL.symm ▸ hL))

end SourceSlice

end YangMillsGlobal
