module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Heat.CurvatureKernelBounds
public import YangMillsGlobal.YMFlow.Defs
public import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import YangMillsGlobal.Heat.BackwardKernelEquation
import YangMillsGlobal.Heat.FormalAdjoint
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.YMFlow.FlatHeat.Fourier
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup

/-! # Spatial row estimates for covariant heat kernels -/

public section

namespace YangMillsGlobal.Proofs

open Filter MeasureTheory Set
open scoped ContDiff Topology

private theorem circleHeatKernel_neg {r : ℝ} (hr : 0 < r) (z : AddCircle (2 * Real.pi)) :
    circleHeatKernel r (-z) = circleHeatKernel r z := by
  induction z using QuotientAddGroup.induction_on with
  | H x =>
    rw [← AddCircle.coe_neg, circleHeatKernel_coe r (-x) hr, circleHeatKernel_coe r x hr]
    apply congrArg ((Real.sqrt (4 * Real.pi * r))⁻¹ * ·)
    calc
      _ = ∑' n : ℤ, Real.exp (-((x + ((-n : ℤ) : ℝ) * (2 * Real.pi)) ^ 2) / (4 * r)) := by
        congr 1
        funext n
        push_cast
        congr 1
        ring
      _ = _ := (Equiv.neg ℤ).tsum_eq
        (fun n : ℤ => Real.exp (-((x + (n : ℝ) * (2 * Real.pi)) ^ 2) / (4 * r)))

private theorem torusHeatKernel_neg {r : ℝ} (hr : 0 < r) (z : Torus2) :
    torusHeatKernel r (-z) = torusHeatKernel r z := by
  unfold torusHeatKernel
  exact Finset.prod_congr rfl (fun i _ => circleHeatKernel_neg hr (z i))

/-- The squared flat row integral is the diagonal value at twice the elapsed time. -/
theorem integral_torusHeatKernel_sub_sq {r : ℝ} (hr : 0 < r) (x : Torus2) :
    (∫ y, torusHeatKernel r (x - y) ^ 2) = torusHeatKernel (2 * r) 0 := by
  rw [integral_sub_left_eq_self (fun z : Torus2 => torusHeatKernel r z ^ 2) volume x]
  simpa only [zero_sub, torusHeatKernel_neg hr, pow_two, two_mul] using
    (integral_torusHeatKernel_mul_sub hr hr (0 : Torus2))

/-- The diagonal of the flat two-torus kernel has the small-lag bound
given by the periodized Gaussian on the lattice. -/
theorem exists_torusHeatKernel_two_mul_zero_le_div :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      torusHeatKernel (2 * r) 0 ≤ C / r := by
  let A := ∑' n : ℤ, Real.exp (-|(n : ℝ)|)
  have hsum : Summable fun n : ℤ => Real.exp (-|(n : ℝ)|) := by
    rw [summable_int_iff_summable_nat_and_neg]
    simpa using Real.summable_exp_neg_nat
  refine ⟨(A ^ 2 + 1) / (8 * Real.pi), by positivity, ?_⟩
  intro r hr h₁
  let τ := 2 * r
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have h₂ : τ ≤ 2 := by dsimp [τ]; linarith
  let g (n : ℤ) := Real.exp (-((n : ℝ) * (2 * Real.pi)) ^ 2 / (4 * τ))
  have hcompare (n : ℤ) : g n ≤ Real.exp (-|(n : ℝ)|) := by
    have habs : |(n : ℝ)| ≤ (n : ℝ) ^ 2 := by
      rw [← sq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact_mod_cast (show n.natAbs ≤ n.natAbs ^ 2 from
        by simpa only [pow_two] using Nat.le_mul_self n.natAbs)
    have hpi : (2 : ℝ) ≤ Real.pi ^ 2 := by
      nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]
    have hprod : τ * |(n : ℝ)| ≤ Real.pi ^ 2 * (n : ℝ) ^ 2 := calc
      _ ≤ 2 * |(n : ℝ)| := mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)
      _ ≤ 2 * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left habs (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right hpi (sq_nonneg _)
    have hden : 0 < 4 * τ := by positivity
    have hfrac : |(n : ℝ)| ≤ ((n : ℝ) * (2 * Real.pi)) ^ 2 / (4 * τ) :=
      (le_div_iff₀ hden).mpr (by nlinarith only [hprod])
    exact Real.exp_le_exp.mpr (by simpa only [neg_div] using neg_le_neg hfrac)
  have hg : Summable g := hsum.of_nonneg_of_le (fun _ => Real.exp_nonneg _) hcompare
  have hTs : (∑' n, g n) ≤ A := hg.tsum_le_tsum hcompare hsum
  have hCircle : circleHeatKernel τ (0 : AddCircle (2 * Real.pi)) ≤
      (Real.sqrt (4 * Real.pi * τ))⁻¹ * A := by
    change circleHeatKernel τ (↑(0 : ℝ) : AddCircle (2 * Real.pi)) ≤ _
    rw [circleHeatKernel_coe τ 0 hτ]
    simp only [zero_add]
    exact mul_le_mul_of_nonneg_left hTs (by positivity)
  change torusHeatKernel τ 0 ≤ _
  rw [torusHeatKernel, Fin.prod_univ_two]
  change circleHeatKernel τ 0 * circleHeatKernel τ 0 ≤ _
  rw [← pow_two]
  calc
    _ ≤ ((Real.sqrt (4 * Real.pi * τ))⁻¹ * A) ^ 2 :=
      pow_le_pow_left₀ (circleHeatKernel_pos τ hτ _).le hCircle 2
    _ = A ^ 2 / (8 * Real.pi * r) := by
      rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity),
        show 4 * Real.pi * τ = 8 * Real.pi * r by dsimp [τ]; ring,
        div_eq_mul_inv, mul_comm]
    _ ≤ _ := by
      rw [div_div]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) (by positivity)

variable {𝔨 E : Type*}
    [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem continuous_fundamentalSol_row {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {L : ℝ → (Torus2 → W) → Torus2 → W} {T s t : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → W →L[ℝ] W}
    (hp : IsFundamentalSolOn L T p) (hs : 0 < s) (hst : s < t) (ht : t ≤ T) (x : Torus2) :
    Continuous (fun y => p s y t x) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  apply continuous_of_continuous_comp_torusProj
  let Q (y : Fin 2 → ℝ) := (s, y, t, ξ)
  have hQ : Continuous Q :=
    continuous_const.prodMk (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  exact continuousOn_univ.mp (hp.1.continuousOn.comp hQ.continuousOn
    (fun _ _ => ⟨hs, hst, ht⟩))

/-- An operator-valued row of a fundamental solution lies in spatial L² at
every strictly positive source gap. -/
theorem memLp_fundamentalSol_row {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {L : ℝ → (Torus2 → W) → Torus2 → W} {T s t : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → W →L[ℝ] W}
    (hp : IsFundamentalSolOn L T p) (hs : 0 < s) (hst : s < t) (ht : t ≤ T) (x : Torus2) :
    MemLp (fun y => p s y t x) 2 (volume : Measure Torus2) := by
  have hA := continuous_fundamentalSol_row hp hs hst ht x
  exact (memLp_two_iff_integrable_sq_norm hA.aestronglyMeasurable).mpr
    ((hA.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))

private theorem integral_norm_sq_row_le_of_pointwise {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : Torus2 → W →L[ℝ] W} (hA : Continuous A) {r c : ℝ} (hr : 0 < r)
    (x : Torus2) (h : ∀ y, ‖A y‖ ≤ c * torusHeatKernel r (x - y)) :
    (∫ y, ‖A y‖ ^ 2) ≤ c ^ 2 * torusHeatKernel (2 * r) 0 := by
  have hFlat : Continuous (fun y => c ^ 2 * torusHeatKernel r (x - y) ^ 2) :=
    ((continuous_torusHeatKernel hr).comp (continuous_const.sub continuous_id)).pow 2
      |>.const_mul (c ^ 2)
  have hle : (∫ y, ‖A y‖ ^ 2) ≤ ∫ y, c ^ 2 * torusHeatKernel r (x - y) ^ 2 :=
    integral_mono ((hA.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
      (hFlat.integrable_of_hasCompactSupport (.of_compactSpace _)) fun y => by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (h y) 2
  simpa only [integral_const_mul, integral_torusHeatKernel_sub_sq hr] using hle

/-- The squared operator-norm row integral of a scalar covariant kernel is
bounded by the flat diagonal at twice the lag. -/
theorem integral_norm_sq_isCovHeatKernel_le
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T s t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsCovHeatKernel act T B p) (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    (hB : ∀ r ∈ Ioo s t, ContDiff ℝ 1 (B r ∘ torusProj)) (x : Torus2) :
    (∫ y, ‖p s y t x‖ ^ 2) ≤ torusHeatKernel (2 * (t - s)) 0 := by
  have hA := continuous_fundamentalSol_row (show IsFundamentalSolOn _ _ p from hp) hs hst ht x
  simpa only [one_pow, one_mul] using integral_norm_sq_row_le_of_pointwise hA
    (sub_pos.mpr hst) (c := 1) x (fun y => by
      simpa only [one_mul] using norm_isCovHeatKernel_le_torusHeatKernel_of_skew
        act hskew hp hs hst ht hB y x)

variable {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The squared row integral loses exactly the square of the exponential
corresponding to the spatial supremum of the curvature potential. -/
theorem integral_norm_sq_isCovHeatKernelCurv_le
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T s t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Ioc 0 T ×ˢ univ))
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    (x : Torus2) :
    (∫ y, ‖q s y t x‖ ^ 2) ≤
      (Real.exp (∫ r in s..t, ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖)) ^ 2 *
        torusHeatKernel (2 * (t - s)) 0 := by
  have hA := continuous_fundamentalSol_row (show IsFundamentalSolOn _ _ q from hq) hs hst ht x
  exact integral_norm_sq_row_le_of_pointwise hA (sub_pos.mpr hst) x
    (fun y => norm_isCovHeatKernelCurv_le_torusHeatKernel S act hskew hB hq hs hst ht y x)

/-- The adjoint one-form kernel row is bounded using the integrated spatial
supremum of the actual two-dimensional curvature component. -/
theorem integral_norm_sq_isCovHeatKernelCurv_bracket_le
    (S : YMHSetting n 𝔨 V) {T s t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔨 →L[ℝ] OneFormVal 𝔨}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    (x : Torus2) :
    (∫ y, ‖q s y t x‖ ^ 2) ≤
      (Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
        (∫ r in s..t, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖))) ^ 2 *
        torusHeatKernel (2 * (t - s)) 0 := by
  have hA := continuous_fundamentalSol_row (show IsFundamentalSolOn _ _ q from hq) hs hst ht x
  exact integral_norm_sq_row_le_of_pointwise hA (sub_pos.mpr hst) x
    (fun y => norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel S hB hq hs hst ht y x)

private noncomputable abbrev rowLift {F : Type*} (u : ℝ → Torus2 → F)
    (q : ℝ × (Fin 2 → ℝ)) :=
  u q.1 (torusProj q.2)

private theorem continuousOn_rowIntegral {a b : ℝ} {f : ℝ → Torus2 → ℝ}
    (hf : Continuous (fun q : Icc a b × Torus2 => f q.1 q.2)) :
    ContinuousOn (fun t => ∫ x, f t x) (Icc a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun t : Icc a b => ∫ x, f t x)
  simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
    (μ := (volume : Measure Torus2)) (s := univ) (f := fun (t : Icc a b) x => f t x)
    hf isCompact_univ

private theorem hasDerivAt_rowIntegral {a b : ℝ} {f df : ℝ → Torus2 → ℝ}
    (hf : Continuous (fun q : Icc a b × Torus2 => f q.1 q.2))
    (hdf : Continuous (fun q : Icc a b × Torus2 => df q.1 q.2))
    (hd : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => f s x) (df t x) t)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => ∫ x, f s x) (∫ x, df t x) t := by
  let I := Icc a b
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have hcont (g : ℝ → Torus2 → ℝ) (hg : Continuous (fun q : I × Torus2 => g q.1 q.2))
      (s : ℝ) (hs : s ∈ I) : Continuous (g s) :=
    hg.comp (continuous_const (y := (⟨s, hs⟩ : I)) |>.prodMk continuous_id)
  obtain ⟨L, hL⟩ := isCompact_univ.bddAbove_image hdf.norm.continuousOn
  have hneigh : ∀ᶠ s in 𝓝 t, s ∈ Ioo a b := Ioo_mem_nhds ht.1 ht.2
  have htI : t ∈ I := Ioo_subset_Icc_self ht
  have hm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (f s) (volume : Measure Torus2) :=
    hneigh.mono fun s hs => (hcont f hf s (Ioo_subset_Icc_self hs)).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hneigh hm
    ((hcont f hf t htI).integrable_of_hasCompactSupport (.of_compactSpace _))
    (hcont df hdf t htI).aestronglyMeasurable
    (Eventually.of_forall fun x s hs =>
      hL ⟨(⟨s, Ioo_subset_Icc_self hs⟩, x), mem_univ _, rfl⟩)
    (integrable_const L) (Eventually.of_forall fun x s hs => hd s hs x)).2

private theorem continuous_rowFlatLap {f : ℝ → Torus2 → ℝ}
    {a b : ℝ} (hab : a < b) (hf : ContDiffOn ℝ 2 (rowLift f) (Icc a b ×ˢ univ)) :
    Continuous (fun q : Icc a b × Torus2 => flatLap (f q.1) q.2) := by
  unfold flatLap
  refine continuous_finsetSum _ (fun j _ => ?_)
  have h₁ := contDiffOn_torusPartial_lift (f := f) hab (m := 1)
    (by simpa only [one_add_one_eq_two] using hf) j
  have h₂ := contDiffOn_torusPartial_lift (f := fun r => torusPartial j (f r)) hab (m := 0)
    (by simpa only [zero_add] using h₁) j
  exact continuous_torusLift_slab (f := fun r => torusPartial j (torusPartial j (f r)))
    h₂.continuousOn

private theorem integral_flatLap_mul_comm {f g : Torus2 → ℝ}
    (hf : ContDiff ℝ 2 (f ∘ torusProj)) (hg : ContDiff ℝ 2 (g ∘ torusProj)) :
    (∫ x, flatLap f x * g x) = ∫ x, f x * flatLap g x := by
  have hpart {u : Torus2 → ℝ} (hu : ContDiff ℝ 2 (u ∘ torusProj)) (j : Fin 2) :
      ContDiff ℝ 1 (torusPartial j u ∘ torusProj) := by
    have h := (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).contDiff.comp
      (hu.fderiv_right (m := 1) (by norm_num))
    rw [show (torusPartial j u ∘ torusProj) =
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) ∘ fderiv ℝ (u ∘ torusProj) from
      funext fun x => torusPartial_torusProj (hu.differentiable (by simp) x) j]
    exact h
  have hleft (j : Fin 2) : Integrable (fun x => torusPartial j (torusPartial j f) x * g x)
      volume := ((continuous_torusPartial (hpart hf j) j).mul
        (continuous_of_continuous_comp_torusProj hg.continuous))
          |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hright (j : Fin 2) : Integrable (fun x => f x * torusPartial j (torusPartial j g) x)
      volume := ((continuous_of_continuous_comp_torusProj hf.continuous).mul
        (continuous_torusPartial (hpart hg j) j))
          |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [flatLap, Fin.sum_univ_two, add_mul, mul_add]
  rw [integral_add (hleft 0) (hleft 1), integral_add (hright 0) (hright 1)]
  exact congrArg₂ (· + ·)
    (by simpa only [Real.inner_apply] using integral_inner_torusPartial_torusPartial_eq hf hg 0)
    (by simpa only [Real.inner_apply] using integral_inner_torusPartial_torusPartial_eq hf hg 1)

private theorem continuous_rowCovD (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔨} {u : ℝ → Torus2 → E}
    (hB : ContDiffOn ℝ 1 (rowLift B) (Icc a b ×ˢ univ))
    (hu : ContDiffOn ℝ 1 (rowLift u) (Icc a b ×ˢ univ)) (j : Fin 2) :
    Continuous (fun q : Icc a b × Torus2 => covD act (B q.1) j (u q.1) q.2) := by
  have hBproj : Continuous (fun q : Icc a b × Torus2 => B q.1 q.2 j) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔨) j).continuous.comp
      (continuous_torusLift_slab (f := B) hB.continuousOn)
  have hAct := act.toContinuousBilinearMap.continuous.comp hBproj
  have hPart := contDiffOn_torusPartial_lift (f := u) hab (m := 0)
    (by simpa only [zero_add] using hu) j
  exact (continuous_torusLift_slab (f := fun r => torusPartial j (u r)) hPart.continuousOn).add
    (hAct.clm_apply (continuous_torusLift_slab (f := u) hu.continuousOn))

/-- Integrated dissipation of the squared norm in a nonmoving torus domain
with any smooth scalar backward heat weight. -/
theorem integral_weighted_norm_sq_add_integral_covD_sq_eq
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔨} {u : ℝ → Torus2 → E}
    (hB : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hu : IsClassicalSolOn (fun r => covLap act (B r)) (Icc a b) u)
    {K : ℝ → Torus2 → ℝ}
    (hK : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => K q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hKb : ∀ r ∈ Ioo a b, ∀ y, HasDerivAt (fun p => K p y) (-flatLap (K r) y) r) :
    (∫ y, K b y * ‖u b y‖ ^ 2) +
      2 * (∫ r in a..b, ∫ y, K r y * ∑ j : Fin 2, ‖covD act (B r) j (u r) y‖ ^ 2) =
      ∫ y, K a y * ‖u a y‖ ^ 2 := by
  let I := Icc a b
  let Q (r : ℝ) (y : Torus2) := ‖u r y‖ ^ 2
  let G (r : ℝ) (y : Torus2) := ∑ j : Fin 2, ‖covD act (B r) j (u r) y‖ ^ 2
  let F (r : ℝ) (y : Torus2) := K r y * Q r y
  let D (r : ℝ) (y : Torus2) :=
    -(flatLap (K r) y * Q r y) + K r y * flatLap (Q r) y - 2 * (K r y * G r y)
  have hu₂ : ContDiffOn ℝ 2 (rowLift u) (I ×ˢ univ) := hu.1.of_le (by simp)
  have hQ : ContDiffOn ℝ 2 (rowLift Q) (I ×ˢ univ) := by
    simpa only [rowLift, Q, real_inner_self_eq_norm_sq] using hu₂.inner ℝ hu₂
  have hQc : Continuous (fun q : I × Torus2 => Q q.1 q.2) :=
    continuous_torusLift_slab (f := Q) hQ.continuousOn
  have hKc : Continuous (fun q : I × Torus2 => K q.1 q.2) :=
    continuous_torusLift_slab (f := K) hK.continuousOn
  have hGc : Continuous (fun q : I × Torus2 => G q.1 q.2) :=
    continuous_finsetSum _ (fun j _ => (continuous_rowCovD act hab hB
      (hu₂.of_le one_le_two) j).norm.pow 2)
  have hLK := continuous_rowFlatLap hab (f := K) hK
  have hLQ := continuous_rowFlatLap hab (f := Q) hQ
  have hD : Continuous (fun q : I × Torus2 => D q.1 q.2) :=
    ((hLK.mul hQc).neg.add (hKc.mul hLQ)).sub ((hKc.mul hGc).const_mul 2)
  have hPoint (r : ℝ) (hr : r ∈ Ioo a b) (y : Torus2) :
      HasDerivAt (fun p => F p y) (D r y) r := by
    have hrI : r ∈ I := Ioo_subset_Icc_self hr
    have hA := contDiff_torusLift_slice hB hrI
    have hU := contDiff_torusLift_slice hu₂ hrI
    have huD := hu.2 r (by rwa [interior_Icc]) y
    have hQD := hasDerivAt_norm_sq_covHeat_of_skew act hskew hA hU y huD
    have hD' := (hKb r hr y).mul hQD
    simp only [F, D, Q, G, sub_self, inner_zero_right, mul_zero, add_zero] at hD' ⊢
    convert hD' using 1
    ring
  have hCancel (r : ℝ) (hr : r ∈ I) : (∫ y, D r y) = -2 * ∫ y, K r y * G r y := by
    have hs (H : ℝ → Torus2 → ℝ) (hh : Continuous (fun q : I × Torus2 => H q.1 q.2)) :
        Continuous (H r) := hh.comp
      (continuous_const (y := (⟨r, hr⟩ : I)) |>.prodMk continuous_id)
    have h₁ : Integrable (fun y => flatLap (K r) y * Q r y) volume :=
      ((hs (fun v => flatLap (K v)) hLK).mul (hs Q hQc))
        |>.integrable_of_hasCompactSupport (.of_compactSpace _)
    have h₂ : Integrable (fun y => K r y * flatLap (Q r) y) volume :=
      ((hs K hKc).mul (hs (fun v => flatLap (Q v)) hLQ))
        |>.integrable_of_hasCompactSupport (.of_compactSpace _)
    have h₃ : Integrable (fun y => K r y * G r y) volume :=
      ((hs K hKc).mul (hs G hGc)).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hNeg : Integrable (fun y => -(flatLap (K r) y * Q r y)) volume := h₁.neg
    have hSum : Integrable
        (fun y => -(flatLap (K r) y * Q r y) + K r y * flatLap (Q r) y) volume :=
      hNeg.add h₂
    have hTwice : Integrable (fun y => 2 * (K r y * G r y)) volume := h₃.const_mul 2
    change (∫ y, -(flatLap (K r) y * Q r y) + K r y * flatLap (Q r) y -
      2 * (K r y * G r y)) = _
    rw [integral_sub hSum hTwice, integral_add hNeg h₂, integral_neg,
      integral_const_mul, integral_flatLap_mul_comm
        (contDiff_torusLift_slice hK hr) (contDiff_torusLift_slice hQ hr)]
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
    (continuousOn_rowIntegral (f := F) (hKc.mul hQc))
    (fun r hr => (hasDerivAt_rowIntegral (f := F) (df := D) (hKc.mul hQc) hD hPoint hr)
      |>.congr_deriv (hCancel r (Ioo_subset_Icc_self hr)))
    ((continuousOn_rowIntegral (f := fun r y => K r y * G r y) (hKc.mul hGc)).const_mul (-2)
      |>.intervalIntegrable_of_Icc hab.le)
  rw [intervalIntegral.integral_const_mul] at hFTC
  change (∫ y, F b y) + 2 * (∫ r in a..b, ∫ y, K r y * G r y) = ∫ y, F a y
  linarith

private theorem isClassicalSolOn_scalar_row_reverse
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T s r t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (rowLift B) (Icc s T ×ˢ univ))
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsCovHeatKernel act T B p) (hs : 0 < s) (hr : r < t) (ht : t ≤ T)
    (x : Torus2) (w : E) :
    IsClassicalSolOn (fun η => covLap act (B (r - η))) (Icc 0 (r - s))
      (fun η y => (p (r - η) y t x).adjoint w) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let Z (q : ℝ × (Fin 2 → ℝ)) := (r - q.1, q.2, t, ξ)
  have hZ : ContDiff ℝ (⊤ : ℕ∞) Z :=
    (contDiff_const.sub contDiff_fst).prodMk
      (contDiff_snd.prodMk (contDiff_const.prodMk contDiff_const))
  have hrtime {η : ℝ} (hη : η ∈ Icc 0 (r - s)) : r - η ∈ Icc s r :=
    ⟨by linarith [hη.2], sub_le_self _ hη.1⟩
  have hKernel : ContDiffOn ℝ (⊤ : ℕ∞)
      (rowLift (fun η y => p (r - η) y t (torusProj ξ))) (Icc 0 (r - s) ×ˢ univ) :=
    hp.1.comp hZ.contDiffOn (fun q hq =>
      ⟨hs.trans_le (hrtime hq.1).1, (hrtime hq.1).2.trans_lt hr, ht⟩)
  let A : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  have hAdj : ContDiff ℝ (⊤ : ℕ∞) (fun M : E →L[ℝ] E => M.adjoint w) := by
    change ContDiff ℝ (⊤ : ℕ∞) ((ContinuousLinearMap.apply ℝ E w) ∘ A)
    exact (ContinuousLinearMap.apply ℝ E w).contDiff.comp A.contDiff
  refine ⟨hAdj.comp_contDiffOn hKernel, ?_⟩
  intro η hη y
  have hηr := hrtime (interior_subset hη)
  have hBh : ContDiffOn ℝ (⊤ : ℕ∞) (rowLift B) (Icc (r - η) T ×ˢ univ) :=
    hB.mono (fun _ hq => ⟨Icc_subset_Icc_left hηr.1 hq.1, hq.2⟩)
  have hD := hasDerivAt_isCovHeatKernel_adjoint_source act hskew hBh hp
    (hs.trans_le hηr.1) (hηr.2.trans_lt hr) ht y (torusProj ξ) w
  simpa only [neg_neg] using hD.comp_const_sub r η

/-- A weighted first covariant derivative estimate for an actual scalar kernel
row on a finite positive-gap slab, with the flat squared row as initial majorant. -/
theorem integral_weighted_covD_sq_isCovHeatKernel_adjoint_le
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T s r t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s T ×ˢ univ))
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsCovHeatKernel act T B p) (hs : 0 < s) (hsr : s < r) (hrt : r < t) (ht : t ≤ T)
    {K : ℝ → Torus2 → ℝ}
    (hK : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => K q.1 (torusProj q.2))
      (Icc 0 (r - s) ×ˢ univ))
    (hKb : ∀ η ∈ Ioo 0 (r - s), ∀ y,
      HasDerivAt (fun v => K v y) (-flatLap (K η) y) η)
    (hnonneg : ∀ η ∈ Icc 0 (r - s), ∀ y, 0 ≤ K η y) (x : Torus2) (w : E) :
    (∫ y, K (r - s) y * ‖(p s y t x).adjoint w‖ ^ 2) +
      2 * (∫ η in 0..(r - s), ∫ y, K η y * ∑ j : Fin 2,
        ‖covD act (B (r - η)) j (fun z => (p (r - η) z t x).adjoint w) y‖ ^ 2) ≤
      ‖w‖ ^ 2 * ∫ y, K 0 y * torusHeatKernel (t - r) (x - y) ^ 2 := by
  let u (η : ℝ) (y : Torus2) := (p (r - η) y t x).adjoint w
  have hpos : 0 < r - s := sub_pos.mpr hsr
  have hQ : ContDiff ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => (r - q.1, q.2)) :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  have hBrev : ContDiffOn ℝ 1 (rowLift (fun η => B (r - η))) (Icc 0 (r - s) ×ˢ univ) := by
    refine (hB.of_le (show (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)).comp hQ.contDiffOn ?_
    intro q hq
    have hs' : s ≤ r - q.1 := by linarith [hq.1.2]
    exact ⟨⟨hs', (sub_le_self r hq.1.1).trans (hrt.le.trans ht)⟩, hq.2⟩
  have hc := isClassicalSolOn_scalar_row_reverse act hskew hB hp hs hrt ht x w
  have hE := integral_weighted_norm_sq_add_integral_covD_sq_eq act hskew hpos hBrev hc hK hKb
  have hK₀ : Continuous (K 0) := continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice hK (show (0 : ℝ) ∈ Icc 0 (r - s) from ⟨le_rfl, hpos.le⟩)).continuous
  have hU₀ : Continuous (u 0) := continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice hc.1 (show (0 : ℝ) ∈ Icc 0 (r - s) from ⟨le_rfl, hpos.le⟩)).continuous
  have hF : Continuous (fun y => torusHeatKernel (t - r) (x - y)) :=
    (continuous_torusHeatKernel (sub_pos.mpr hrt)).comp (continuous_const.sub continuous_id)
  have hI : (∫ y, K 0 y * ‖u 0 y‖ ^ 2) ≤
      ∫ y, ‖w‖ ^ 2 * (K 0 y * torusHeatKernel (t - r) (x - y) ^ 2) := by
    refine integral_mono
      ((hK₀.mul (hU₀.norm.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _))
      (((hK₀.mul (hF.pow 2)).const_mul (‖w‖ ^ 2)).integrable_of_hasCompactSupport
        (.of_compactSpace _)) ?_
    intro y
    have hBs (η : ℝ) (hη : η ∈ Ioo r t) : ContDiff ℝ 1 (B η ∘ torusProj) :=
      contDiff_torusLift_slice (hB.of_le (by simp))
        ⟨hsr.le.trans hη.1.le, hη.2.le.trans ht⟩
    have hpt := norm_isCovHeatKernel_le_torusHeatKernel_of_skew act hskew hp
      (hs.trans hsr) hrt ht hBs y x
    have hu₀ : ‖u 0 y‖ ≤ torusHeatKernel (t - r) (x - y) * ‖w‖ := by
      simp only [u, sub_zero]
      exact ((p r y t x).adjoint.le_opNorm w).trans
        (mul_le_mul_of_nonneg_right
          (((ContinuousLinearMap.adjoint (𝕜 := ℝ)).norm_map (p r y t x)).trans_le hpt)
          (norm_nonneg _))
    have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu₀ 2)
      (hnonneg 0 ⟨le_rfl, hpos.le⟩ y)
    simpa only [mul_pow, mul_left_comm, mul_comm] using hsq
  rw [integral_const_mul] at hI
  have hout := hE.trans_le hI
  simpa only [u, sub_sub_cancel, sub_zero] using hout

/-- With the unit heat weight the scalar kernel derivative dissipation is
controlled by the flat diagonal at twice the terminal lag of the initial row. -/
theorem integral_covD_sq_isCovHeatKernel_adjoint_le
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T s r t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s T ×ˢ univ))
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsCovHeatKernel act T B p) (hs : 0 < s) (hsr : s < r) (hrt : r < t) (ht : t ≤ T)
    (x : Torus2) (w : E) :
    (∫ y, ‖(p s y t x).adjoint w‖ ^ 2) +
      2 * (∫ η in 0..(r - s), ∫ y, ∑ j : Fin 2,
        ‖covD act (B (r - η)) j (fun z => (p (r - η) z t x).adjoint w) y‖ ^ 2) ≤
      ‖w‖ ^ 2 * torusHeatKernel (2 * (t - r)) 0 := by
  have hK : ∀ η ∈ Ioo 0 (r - s), ∀ y,
      HasDerivAt (fun _ : ℝ => (1 : ℝ)) (-flatLap (fun _ : Torus2 => (1 : ℝ)) y) η := by
    intro η _ y
    have hzero : flatLap (fun _ : Torus2 => (1 : ℝ)) y = 0 := by
      simp [flatLap, torusPartial]
    rw [hzero, neg_zero]
    exact hasDerivAt_const η 1
  simpa only [one_mul, integral_torusHeatKernel_sub_sq (sub_pos.mpr hrt)] using
    integral_weighted_covD_sq_isCovHeatKernel_adjoint_le act hskew hB hp hs hsr hrt ht
      (K := fun _ _ => 1) contDiffOn_const hK (fun _ _ _ => zero_le_one) x w

end YangMillsGlobal.Proofs
