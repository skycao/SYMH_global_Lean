module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import YangMillsGlobal.Frozen.Analysis.IsRepresentedBy
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagationCurv
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Frozen.SYMHEps.PairKernel

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.Compact
import YangMillsGlobal.Gauge.FourierDensity
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.YMFlow.Bracket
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

end YangMillsGlobal
