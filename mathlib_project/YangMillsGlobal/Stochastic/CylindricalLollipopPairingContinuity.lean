module

public import YangMillsGlobal.Heat.CurvaturePropagationKernelPairing
public import YangMillsGlobal.Stochastic.CylindricalPathIntegral

import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.Separation.Hausdorff
import YangMillsGlobal.Gauge.FourierDensity
import YangMillsGlobal.Gauge.NegHolderCompleteness
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Continuity of the outgoing pairing on a positive terminal slab -/

public section

open Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace Pointwise

namespace YangMillsGlobal

private abbrev LollipopCover := Fin 2 → ℝ

private noncomputable def lollipopPeriodCube : Set LollipopCover :=
  Set.univ.pi fun _ => Icc (0 : ℝ) (2 * Real.pi)

private theorem lollipop_isCompactPeriodCube : IsCompact lollipopPeriodCube :=
  isCompact_univ_pi fun _ => isCompact_Icc

private theorem lollipop_iteratedFDeriv_torusLift_congr (f : Torus2 → ℝ) (j : ℕ)
    {x y : LollipopCover} (hxy : torusProj x = torusProj y) :
    iteratedFDeriv ℝ j (f ∘ torusProj) x = iteratedFDeriv ℝ j (f ∘ torusProj) y := by
  have ht (z : LollipopCover) : torusProj (z + (y - x)) = torusProj z := by
    funext i
    have hi : (x i : AddCircle (2 * Real.pi)) = (y i : AddCircle (2 * Real.pi)) :=
      congrFun hxy i
    simp [torusProj, hi]
  have hf : (fun z => (f ∘ torusProj) (z + (y - x))) = f ∘ torusProj := by
    funext z
    simp only [Function.comp_apply, ht]
  have hd := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := f ∘ torusProj) j (y - x) x
  rw [hf, show x + (y - x) = y by abel] at hd
  exact hd

private theorem exists_lift_periodCube_rep (y : LollipopCover) :
    ∃ y' ∈ Icc (0 : LollipopCover) (fun _ => 2 * Real.pi), torusProj y = torusProj y' := by
  have h (i : Fin 2) : ∃ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      (t : AddCircle (2 * Real.pi)) = (y i : AddCircle (2 * Real.pi)) := by
    have hi : (y i : AddCircle (2 * Real.pi)) ∈
        ((↑) : ℝ → AddCircle (2 * Real.pi)) '' Icc (0 : ℝ) (0 + 2 * Real.pi) := by
      rw [AddCircle.coe_image_Icc_eq]
      exact mem_univ _
    simpa only [zero_add, Set.mem_image] using hi
  choose y' hy hy' using h
  exact ⟨y', ⟨fun i => (hy i).1, fun i => (hy i).2⟩,
    funext fun i => (hy' i).symm⟩

/-- A jointly smooth lift gives smooth spatial slices at every point of a
uniquely differentiable parameter domain. -/
private theorem lollipop_contDiff_torusSlice_of_contDiffOn {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : H → Torus2 → E} {D : Set H}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : H × LollipopCover => f p.1 (torusProj p.2)) (D ×ˢ univ))
      {u : H} (hu : u ∈ D) : ContDiff ℝ (⊤ : ℕ∞) (f u ∘ torusProj) := by
  rw [← contDiffOn_univ]
  exact hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun _ _ => ⟨hu, mem_univ _⟩)

/-- Spatial derivatives of a jointly smooth lifted kernel are jointly
continuous on a parameter domain with the unique differentiability property. -/
private theorem lollipop_continuousOn_iteratedFDeriv_torusSlice_of_uniqueDiffOn
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : H → Torus2 → E} {D : Set H}
    (hD : UniqueDiffOn ℝ D)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : H × LollipopCover => f p.1 (torusProj p.2)) (D ×ˢ univ)) (j : ℕ) :
    ContinuousOn
      (fun p : H × LollipopCover => iteratedFDeriv ℝ j (f p.1 ∘ torusProj) p.2)
      (D ×ˢ univ) := by
  let S := D ×ˢ (univ : Set LollipopCover)
  let F (p : H × LollipopCover) := f p.1 (torusProj p.2)
  let L := ContinuousLinearMap.inr ℝ H LollipopCover
  let R := ContinuousMultilinearMap.compContinuousLinearMapL (ι := Fin j)
    (F := E) (fun _ => L)
  have hS : UniqueDiffOn ℝ S := hD.prod uniqueDiffOn_univ
  refine (R.continuous.comp_continuousOn
    (hf.continuousOn_iteratedFDerivWithin (by simp) hS)).congr ?_
  intro p hp
  let a : H × LollipopCover := (p.1, 0)
  let G (z : H × LollipopCover) := F (z + a)
  let A := (fun z : H × LollipopCover => z + a) ⁻¹' S
  have hAeq : A = (fun z : H × LollipopCover => z + -a) '' S := by
    ext z
    constructor
    · intro hz
      exact ⟨z + a, hz, add_neg_cancel_right z a⟩
    · rintro ⟨y, hy, rfl⟩
      change y + -a + a ∈ S
      simpa only [neg_add_cancel_right] using hy
  have hA : UniqueDiffOn ℝ A := by
    rw [hAeq]
    exact hS.image (f' := fun _ => ContinuousLinearMap.id ℝ _)
      (fun z _ => ((hasFDerivAt_id z).add_const (-a)).hasFDerivWithinAt)
      (fun _ _ => denseRange_id)
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) G A :=
    hf.comp (contDiff_id.add contDiff_const).contDiffOn (fun _ hz => hz)
  have hp₁ : p.1 ∈ D := hp.1
  have hPre : L ⁻¹' A = univ := by
    ext z
    simp [A, S, L, a, hp₁]
  have hL : L p.2 ∈ A := by
    change p.2 ∈ L ⁻¹' A
    rw [hPre]
    exact mem_univ _
  have hU : UniqueDiffOn ℝ (L ⁻¹' A) := by rw [hPre]; exact uniqueDiffOn_univ
  have h := L.iteratedFDerivWithin_comp_right hG hA hU hL (i := j) (by simp)
  rw [hPre, iteratedFDerivWithin_univ] at h
  change iteratedFDeriv ℝ j (G ∘ L) p.2 =
    (iteratedFDerivWithin ℝ j G A (L p.2)).compContinuousLinearMap (fun _ => L) at h
  have hGL : G ∘ L = f p.1 ∘ torusProj := by funext z; simp [G, F, L, a]
  have hAdd : L p.2 + a = p := by simp [L, a]
  have hAS : a +ᵥ A = S := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      change y + a ∈ S at hy
      simpa only [vadd_eq_add, add_comm] using hy
    · intro hz
      refine ⟨z - a, ?_, by simp [vadd_eq_add]⟩
      change z - a + a ∈ S
      simpa only [sub_add_cancel] using hz
  have hWithin : iteratedFDerivWithin ℝ j G A (L p.2) =
      iteratedFDerivWithin ℝ j F S p := by
    change iteratedFDerivWithin ℝ j (fun z => F (z + a)) A (L p.2) = _
    rw [iteratedFDerivWithin_comp_add_right, hAS, hAdd]
  rw [hGL, hWithin] at h
  exact h

/-- On a compact parameter set, spatial test seminorms have a uniform
modulus, including at a closed terminal face. -/
private theorem lollipop_exists_cNorm_sub_le_of_contDiffOn_compact {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {f : H → Torus2 → ℝ} {D S : Set H}
    (hD : UniqueDiffOn ℝ D) (hS : IsCompact S) (hSD : S ⊆ D)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : H × LollipopCover => f p.1 (torusProj p.2)) (D ×ˢ univ))
      (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u ∈ S, ∀ v ∈ S, dist u v < δ → cNorm k (f u - f v) ≤ ε := by
  let C := Icc (0 : LollipopCover) (fun _ => 2 * Real.pi)
  have hC : IsCompact (S ×ˢ C) := hS.prod isCompact_Icc
  have hCD : S ×ˢ C ⊆ D ×ˢ (univ : Set LollipopCover) :=
    fun _ p => ⟨hSD p.1, mem_univ _⟩
  let η := ε / (k + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  have hmod (j : Fin (k + 1)) : ∃ δ > 0, ∀ u ∈ S, ∀ v ∈ S, dist u v < δ →
      ∀ y : LollipopCover,
        ‖iteratedFDeriv ℝ j.val ((f u - f v) ∘ torusProj) y‖ ≤ η := by
    have hj :=
      (lollipop_continuousOn_iteratedFDeriv_torusSlice_of_uniqueDiffOn hD hf j.val).mono hCD
    obtain ⟨δ, hδ, h⟩ :=
      Metric.uniformContinuousOn_iff.mp (hC.uniformContinuousOn_of_continuous hj) η hη
    refine ⟨δ, hδ, fun u hu v hv huv y => ?_⟩
    obtain ⟨y', hy', hyy'⟩ := exists_lift_periodCube_rep y
    change ‖iteratedFDeriv ℝ j.val (f u ∘ torusProj - f v ∘ torusProj) y‖ ≤ η
    rw [iteratedFDeriv_sub
      ((lollipop_contDiff_torusSlice_of_contDiffOn hf (hSD hu)).of_le (by simp))
      ((lollipop_contDiff_torusSlice_of_contDiffOn hf (hSD hv)).of_le (by simp)),
      Pi.sub_apply,
      lollipop_iteratedFDeriv_torusLift_congr (f u) j.val hyy',
      lollipop_iteratedFDeriv_torusLift_congr (f v) j.val hyy']
    have hp : dist (u, y') (v, y') < δ := by rwa [dist_prod_same_right]
    simpa only [dist_eq_norm] using (h (u, y') ⟨hu, hy'⟩ (v, y') ⟨hv, hy'⟩ hp).le
  choose d hd hclose using hmod
  let U := Finset.univ.image d
  have hne : U.Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
  let δ := U.min' hne
  have hδ : 0 < δ := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.1 (U.min'_mem hne)
    rw [show δ = d j from hj.symm]
    exact hd j
  refine ⟨δ, hδ, fun u hu v hv huv => ?_⟩
  unfold cNorm
  calc
    _ ≤ ∑ _j ∈ Finset.range (k + 1), η := by
      apply Finset.sum_le_sum
      intro j hj
      let i : Fin (k + 1) := ⟨j, Finset.mem_range.mp hj⟩
      have hi : δ ≤ d i := U.min'_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      exact ciSup_le (hclose i u hu v hv (huv.trans_le hi))
    _ = ε := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      rw [mul_comm]
      exact div_mul_cancel₀ _ (by positivity)

private theorem lollipop_cNorm_nonneg (k : ℕ) (f : Torus2 → ℝ) : 0 ≤ cNorm k f :=
  Finset.sum_nonneg fun _ _ => Real.iSup_nonneg fun _ => norm_nonneg _

private theorem lollipop_cNorm_add_le (k : ℕ) (f g : Torus2 → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj))
    (hg : ContDiff ℝ (⊤ : ℕ∞) (g ∘ torusProj)) :
    cNorm k (f + g) ≤ cNorm k f + cNorm k g := by
  let φf : testFunctions := ⟨f, hf⟩
  let φg : testFunctions := ⟨g, hg⟩
  unfold cNorm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j hj
  apply ciSup_le
  intro y
  have hcomp : (f + g) ∘ torusProj = (f ∘ torusProj) + (g ∘ torusProj) := rfl
  rw [hcomp]
  rw [iteratedFDeriv_add (hf.of_le (by simp)) (hg.of_le (by simp)), Pi.add_apply]
  calc
    ‖iteratedFDeriv ℝ j (f ∘ torusProj) y + iteratedFDeriv ℝ j (g ∘ torusProj) y‖ ≤
        ‖iteratedFDeriv ℝ j (f ∘ torusProj) y‖ +
          ‖iteratedFDeriv ℝ j (g ∘ torusProj) y‖ := norm_add_le _ _
    _ ≤ (⨆ z, ‖iteratedFDeriv ℝ j (f ∘ torusProj) z‖) +
          ⨆ z, ‖iteratedFDeriv ℝ j (g ∘ torusProj) z‖ :=
      add_le_add
        (le_ciSup (bddAbove_norm_iteratedFDeriv_comp_torusProj φf j) y)
        (le_ciSup (bddAbove_norm_iteratedFDeriv_comp_torusProj φg j) y)

private noncomputable def lollipopTestSlice {H : Type*} (f : H → Torus2 → ℝ)
    (p : H) : testFunctions :=
  open Classical in if h : f p ∈ testFunctions then ⟨f p, h⟩ else 0

private theorem lollipop_coeTestSlice {H : Type*} {f : H → Torus2 → ℝ} {p : H}
    (h : f p ∈ testFunctions) : (lollipopTestSlice f p : Torus2 → ℝ) = f p := by
  simp only [lollipopTestSlice, dite_eq_left h]

/-- A little negative-Hölder path can be evaluated continuously against a
jointly smooth compactly varying family of scalar tests. -/
private theorem lollipop_continuousOn_negHolder_apply_varyingTest
    {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {κ : ℝ} {I : Set ℝ} {D S : Set H} {u : ℝ → TestDual E}
    (hκ : 0 < κ) (hκ₂ : κ ≤ 2) (hu : IsContNegHolderOn (-κ) I u)
    {τ : H → ℝ} (hτ : Continuous τ)
    (hτS : ∀ p ∈ S, τ p ∈ I)
    {f : H → Torus2 → ℝ} (φ : H → testFunctions)
    (hD : UniqueDiffOn ℝ D) (hS : IsCompact S) (hSD : S ⊆ D)
    (hCoe0 : ∀ p ∈ S, (φ p : Torus2 → ℝ) = f p)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : H × LollipopCover => f p.1 (torusProj p.2)) (D ×ˢ univ)) :
    ContinuousOn (fun p => u (τ p) (φ p)) S := by
  have hCoe (p : H) (hp : p ∈ S) : (φ p : Torus2 → ℝ) = f p := hCoe0 p hp
  have hCNormDiff (p : H) (hp : p ∈ S) :
      Tendsto (fun z => cNorm 6 (f z - f p)) (𝓝[S] p) (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨δ, hδ, hclose⟩ := lollipop_exists_cNorm_sub_le_of_contDiffOn_compact
      hD hS hSD hf 6 (by linarith : 0 < ε / 2)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds p hδ)] with z hz hzball
    have hdist : dist z p < δ := Metric.mem_ball.mp hzball
    have hle := hclose z hz p hp hdist
    have hnonneg := lollipop_cNorm_nonneg 6 (f z - f p)
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] using
      (lt_of_le_of_lt hle (by linarith : ε / 2 < ε))
  have hEval (p : H) (hp : p ∈ S) :
      Tendsto (fun z => u (τ z) (φ z)) (𝓝[S] p) (𝓝 (u (τ p) (φ p))) := by
    let N (z : H) := negHolderNorm (-κ) (u (τ z) - u (τ p))
    have hτp : τ p ∈ I := hτS p hp
    have hτWithin : Tendsto τ (𝓝[S] p) (𝓝[I] (τ p)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨(hτ.continuousAt).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact hτS z hz
    have hN : Tendsto N (𝓝[S] p) (𝓝 0) := (hu.2 (τ p) hτp).comp hτWithin
    have hNReal : Tendsto (fun z => (N z).toReal) (𝓝[S] p) (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hN
    have hNfinite : ∀ᶠ z : H in 𝓝[S] p, N z ≠ ⊤ :=
      (hN.eventually (Iio_mem_nhds (show (0 : ℝ≥0∞) < ⊤ by simp))).mono
        fun _ hz => ne_of_lt hz
    have hN₀finite : negHolderNorm (-κ) (u (τ p)) ≠ ⊤ :=
      negHolderNorm_ne_top_of_mem_negHolderSpace (neg_lt_zero.mpr hκ) (hu.1 (τ p) hτp)
    have hCNormClose : ∀ᶠ z : H in 𝓝[S] p,
        cNorm 6 (f z) ≤ cNorm 6 (f p) + 1 := by
      obtain ⟨δ, hδ, hclose⟩ := lollipop_exists_cNorm_sub_le_of_contDiffOn_compact
        hD hS hSD hf 6 (by norm_num : (0 : ℝ) < 1)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Metric.ball_mem_nhds p hδ)] with z hz hzball
      have hdist : dist z p < δ := Metric.mem_ball.mp hzball
      have hdiff := hclose z hz p hp hdist
      have hzD : z ∈ D := hSD hz
      have hpD : p ∈ D := hSD hp
      have hzf := lollipop_contDiff_torusSlice_of_contDiffOn hf hzD
      have hpf := lollipop_contDiff_torusSlice_of_contDiffOn hf hpD
      have hAdd := lollipop_cNorm_add_le 6 (f z - f p) (f p)
        (hzf.sub hpf) hpf
      have heq : f z = (f z - f p) + f p := by funext y; simp
      rw [← heq] at hAdd
      exact hAdd.trans (by simpa [add_comm] using add_le_add_right hdiff (cNorm 6 (f p)))
    have hB : 0 ≤ cNorm 6 (f p) + 1 := by
      exact add_nonneg (lollipop_cNorm_nonneg 6 (f p)) (by norm_num)
    have hC : 0 ≤ negNormOrderConst := by
      unfold negNormOrderConst
      positivity
    have hMajor₁ : Tendsto
        (fun z => negNormOrderConst * (N z).toReal * (cNorm 6 (f p) + 1))
        (𝓝[S] p) (𝓝 0) := by
      simpa only [mul_zero] using
        ((hNReal.const_mul negNormOrderConst).const_mul (cNorm 6 (f p) + 1)).congr'
          (Eventually.of_forall fun _ => by ring)
    have hErr₁ : Tendsto
        (fun z => (u (τ z) - u (τ p)) (φ z)) (𝓝[S] p) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun z =>
        negNormOrderConst * (N z).toReal * (cNorm 6 (f p) + 1)) ?_ hMajor₁
      filter_upwards [hNfinite, hCNormClose, self_mem_nhdsWithin] with z hfin hclose hz
      have hbound := norm_apply_le_negHolderNorm_mul_cNorm hκ hκ₂ hfin (φ z)
      have hcoe := hCoe z hz
      rw [hcoe] at hbound
      have hreal : 0 ≤ (N z).toReal := ENNReal.toReal_nonneg
      have hcoef : 0 ≤ negNormOrderConst * (N z).toReal := mul_nonneg hC hreal
      calc
        ‖(u (τ z) - u (τ p)) (φ z)‖ ≤
            negNormOrderConst * (N z).toReal * cNorm 6 (f z) := hbound
        _ ≤ negNormOrderConst * (N z).toReal * (cNorm 6 (f p) + 1) :=
            mul_le_mul_of_nonneg_left hclose hcoef
    have hCoeff₀ : 0 ≤ negNormOrderConst * (negHolderNorm (-κ) (u (τ p))).toReal :=
      mul_nonneg hC ENNReal.toReal_nonneg
    have hMajor₂ : Tendsto
        (fun z => negNormOrderConst * (negHolderNorm (-κ) (u (τ p))).toReal *
          cNorm 6 (f z - f p)) (𝓝[S] p) (𝓝 0) := by
      simpa only [mul_zero] using
        (hCNormDiff p hp).const_mul
          (negNormOrderConst * (negHolderNorm (-κ) (u (τ p))).toReal)
    have hErr₂ : Tendsto (fun z => u (τ p) (φ z - φ p)) (𝓝[S] p) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun z =>
        negNormOrderConst * (negHolderNorm (-κ) (u (τ p))).toReal * cNorm 6 (f z - f p)
        ) ?_ hMajor₂
      filter_upwards [self_mem_nhdsWithin] with z hz
      have htest : cNorm 6 (φ z - φ p : testFunctions) = cNorm 6 (f z - f p) := by
        apply congrArg (cNorm 6)
        ext y
        simp only [Submodule.coe_sub]
        rw [hCoe z hz, hCoe p hp]
      rw [← htest]
      exact norm_apply_le_negHolderNorm_mul_cNorm hκ hκ₂ hN₀finite (φ z - φ p)
    have heval (z : H) :
        u (τ z) (φ z) - u (τ p) (φ p) =
          (u (τ z) - u (τ p)) (φ z) + u (τ p) (φ z - φ p) := by
      simp only [LinearMap.sub_apply, map_sub]
      abel
    have hsum : Tendsto (fun z => u (τ z) (φ z) - u (τ p) (φ p))
        (𝓝[S] p) (𝓝 0) := by
      have hh := hErr₁.add hErr₂
      simpa only [zero_add] using hh.congr' (Eventually.of_forall fun z => (heval z).symm)
    exact (tendsto_sub_nhds_zero_iff).mp hsum
  intro p hp
  exact hEval p hp

/-- The outgoing heat-kernel pairing is continuous jointly in source time,
positive lag, and terminal point on a compact positive slab. The torus
terminal coordinate is descended from a compact period cube after the
parameter estimate is proved on lifted representatives. -/
theorem continuousOn_pairKernel_lollipopOutgoing
    {n : ℕ} {𝔤 V : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {S : YMHSetting n 𝔤 V} {T H a R κ : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hκ : 0 < κ) (hκ₁ : κ < 1)
    (ha : 0 < a) (haT : a ≤ T) (hR : 0 < R) (h2R : 2 * R ≤ H)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket (T + H) B q)
    {u : ℝ → TestDual (OneFormVal 𝔤)}
    (hu : IsContNegHolderOn (-κ) (Icc 0 T) u) :
    Continuous (fun p : (Icc a T × Icc R (2 * R)) × Torus2 =>
      pairKernel (u (p.1.1 : ℝ))
        (fun y => q (p.1.1 : ℝ) y ((p.1.1 : ℝ) + (p.1.2 : ℝ)) p.2)) := by
  classical
  let Y := OneFormVal 𝔤
  let Cover := LollipopCover
  let Hparam := (ℝ × ℝ) × Cover
  let Dtime : Set (ℝ × ℝ) :=
    {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 ≤ T + H}
  let D : Set Hparam := Dtime ×ˢ (univ : Set Cover)
  let C := T + H
  have hH : 0 < H := lt_of_lt_of_le (by linarith : 0 < 2 * R) h2R
  have hT : 0 < T := lt_of_lt_of_le ha haT
  have hC : 0 < C := by linarith
  have hConv : Convex ℝ Dtime := by
    intro x hx y hy θ₁ θ₂ hθ₁ hθ₂ hθ
    change 0 < (θ₁ • x + θ₂ • y).1 ∧
      0 < (θ₁ • x + θ₂ • y).2 ∧
      (θ₁ • x + θ₂ • y).1 + (θ₁ • x + θ₂ • y).2 ≤ C
    rcases hx with ⟨hx₁, hx₂, hx₃⟩
    rcases hy with ⟨hy₁, hy₂, hy₃⟩
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_smul, Prod.snd_smul, smul_eq_mul]
    constructor
    · by_cases hzero : θ₁ = 0
      · have hθ₂ : θ₂ = 1 := by linarith
        simpa [hzero, hθ₂] using hy₁
      · have hpos : 0 < θ₁ := lt_of_le_of_ne hθ₁ (Ne.symm hzero)
        exact add_pos_of_pos_of_nonneg (mul_pos hpos hx₁)
          (mul_nonneg hθ₂ hy₁.le)
    constructor
    · by_cases hzero : θ₁ = 0
      · have hθ₂ : θ₂ = 1 := by linarith
        simpa [hzero, hθ₂] using hy₂
      · have hpos : 0 < θ₁ := lt_of_le_of_ne hθ₁ (Ne.symm hzero)
        exact add_pos_of_pos_of_nonneg (mul_pos hpos hx₂)
          (mul_nonneg hθ₂ hy₂.le)
    · have h₁ : θ₁ * (x.1 + x.2) ≤ θ₁ * C := mul_le_mul_of_nonneg_left hx₃ hθ₁
      have h₂ : θ₂ * (y.1 + y.2) ≤ θ₂ * C := mul_le_mul_of_nonneg_left hy₃ hθ₂
      calc
        θ₁ * x.1 + θ₂ * y.1 + (θ₁ * x.2 + θ₂ * y.2) =
            θ₁ * (x.1 + x.2) + θ₂ * (y.1 + y.2) := by ring
        _ ≤ θ₁ * C + θ₂ * C := add_le_add h₁ h₂
        _ = C := by rw [← add_mul, hθ, one_mul]
  have hOpen : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < C} := by
    have h₁ : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
    have h₂ : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
    have h₃ : IsOpen {p : ℝ × ℝ | p.1 + p.2 < C} :=
      isOpen_lt (continuous_fst.add continuous_snd) continuous_const
    rw [show {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < C} =
      {p | 0 < p.1} ∩ {p | 0 < p.2} ∩ {p | p.1 + p.2 < C} by
        ext p
        simp only [Set.mem_setOf_eq, Set.mem_inter_iff, and_assoc]]
    exact (h₁.inter h₂).inter h₃
  have hOpenSub : {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < C} ⊆ Dtime := by
    intro p hp
    exact ⟨hp.1, hp.2.1, hp.2.2.le⟩
  have hInterior : (interior Dtime).Nonempty := by
    refine ⟨(C / 4, C / 4), interior_maximal hOpenSub hOpen ?_⟩
    simp only [Set.mem_setOf_eq]
    refine ⟨by linarith [hC], by linarith [hC], ?_⟩
    linarith [hC]
  have hDtime : UniqueDiffOn ℝ Dtime := uniqueDiffOn_convex hConv hInterior
  have hD : UniqueDiffOn ℝ D := hDtime.prod uniqueDiffOn_univ
  let Sparam : Set Hparam :=
    ((Icc a T ×ˢ Icc R (2 * R)) ×ˢ lollipopPeriodCube)
  have hS : IsCompact Sparam :=
    (isCompact_Icc.prod isCompact_Icc).prod lollipop_isCompactPeriodCube
  have hSD : Sparam ⊆ D := by
    rintro ⟨⟨b, s⟩, x⟩ ⟨⟨hb₁, hs₁⟩, hx⟩
    refine ⟨⟨lt_of_lt_of_le ha hb₁.1, lt_of_lt_of_le hR hs₁.1, ?_⟩, mem_univ _⟩
    linarith [hb₁.2, hs₁.2, h2R]
  let K (p : Hparam) : Torus2 → Y →L[ℝ] Y := fun y =>
    q p.1.1 y (p.1.1 + p.1.2) (torusProj p.2)
  have hMap : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : ((ℝ × ℝ) × Cover) × Cover =>
        (z.1.1.1, (z.2, (z.1.1.1 + z.1.1.2, z.1.2)))) := by
    fun_prop
  have hMapDomain : ∀ z ∈ D ×ˢ (univ : Set Cover),
      (fun z : ((ℝ × ℝ) × Cover) × Cover =>
        (z.1.1.1, (z.2, (z.1.1.1 + z.1.1.2, z.1.2)))) z ∈
          {w : ℝ × Cover × ℝ × Cover |
            0 < w.1 ∧ w.1 < w.2.2.1 ∧ w.2.2.1 ≤ T + H} := by
    rintro z hz
    have htime : z.1.1 ∈ Dtime := hz.1.1
    rcases htime with ⟨hb, hs, hsum⟩
    change 0 < z.1.1.1 ∧ z.1.1.1 < z.1.1.1 + z.1.1.2 ∧
      z.1.1.1 + z.1.1.2 ≤ T + H
    exact ⟨hb, by linarith, hsum⟩
  have hK : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Hparam × Cover => K z.1 (torusProj z.2)) (D ×ˢ univ) := by
    change ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Hparam × Cover =>
        q z.1.1.1 (torusProj z.2) (z.1.1.1 + z.1.1.2) (torusProj z.1.2))
      (D ×ˢ univ)
    exact hq.1.comp hMap.contDiffOn hMapDomain
  let e := stdOrthonormalBasis ℝ Y
  let m (i j : Fin (Module.finrank ℝ Y)) (p : Hparam) (y : Torus2) : ℝ :=
    inner ℝ (e j) (K p y (e i))
  have hEval (i : Fin (Module.finrank ℝ Y)) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Hparam × Cover => (K z.1 (torusProj z.2)) (e i)) (D ×ˢ univ) := by
    have h := (((ContinuousLinearMap.apply (𝕜 := ℝ) (E' := Y) (Fₗ' := Y) (e i) :
        (Y →L[ℝ] Y) →L[ℝ] Y)).contDiff.comp_contDiffOn hK)
    refine h.congr ?_
    intro z hz
    rfl
  have hm (i j : Fin (Module.finrank ℝ Y)) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Hparam × Cover => m i j z.1 (torusProj z.2)) (D ×ˢ univ) :=
    (innerSL ℝ (e j)).contDiff.comp_contDiffOn (hEval i)
  let φ (i j : Fin (Module.finrank ℝ Y)) : Hparam → testFunctions :=
    lollipopTestSlice (m i j)
  have hφ (i j : Fin (Module.finrank ℝ Y)) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Hparam × Cover =>
        (φ i j z.1 : Torus2 → ℝ) (torusProj z.2)) (D ×ˢ univ) := by
    apply (hm i j).congr
    intro z hz
    exact congrFun (lollipop_coeTestSlice
      (lollipop_contDiff_torusSlice_of_contDiffOn (hm i j) hz.1)) _
  have hApply (i j : Fin (Module.finrank ℝ Y)) :
      ContinuousOn (fun p : Hparam => u p.1.1 (φ i j p)) Sparam := by
    apply lollipop_continuousOn_negHolder_apply_varyingTest hκ
      (by linarith : κ ≤ 2) hu (τ := fun p : Hparam => p.1.1)
      continuous_fst.fst ?_ (f := m i j) (φ i j) hD hS hSD ?_ (hm i j)
    intro p hp
    exact Icc_subset_Icc (le_of_lt ha) le_rfl hp.1.1
    intro p hp
    exact lollipop_coeTestSlice
      (lollipop_contDiff_torusSlice_of_contDiffOn (hm i j) (hSD hp))
  have hEntry (i j : Fin (Module.finrank ℝ Y)) : ContinuousOn
      (fun p : Hparam => inner ℝ (u p.1.1 (φ i j p)) (e i)) Sparam :=
    (hApply i j).inner continuousOn_const
  have hSum : ContinuousOn (fun p : Hparam =>
      ∑ i, ∑ j,
        inner ℝ (u p.1.1 (φ i j p)) (e i) • e j) Sparam := by
    exact continuousOn_finsetSum Finset.univ fun i _ =>
      continuousOn_finsetSum Finset.univ fun j _ =>
        (hEntry i j).smul continuousOn_const
  let raw (p : Hparam) : Y :=
    pairKernel (u p.1.1) (fun y => q p.1.1 y (p.1.1 + p.1.2) (torusProj p.2))
  have hRawCont : ContinuousOn raw Sparam := by
    refine hSum.congr ?_
    intro p hp
    change pairKernel (u p.1.1) (K p) = _
    have hKp := lollipop_contDiff_torusSlice_of_contDiffOn hK (hSD hp)
    rw [pairKernel_eq_sum_matrixTests (u p.1.1) (K p) hKp]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have htest : pairKernelMatrixTest (K p) hKp i j = φ i j p := by
      apply Subtype.ext
      funext y
      change inner ℝ (e j) (K p y (e i)) = (φ i j p : Torus2 → ℝ) y
      rw [lollipop_coeTestSlice
        (lollipop_contDiff_torusSlice_of_contDiffOn (hm i j) (hSD hp))]
    rw [htest]
  have hRaw : Continuous (fun p : Sparam => raw p.1) := by
    rw [continuousOn_iff_continuous_domRestrict] at hRawCont
    exact hRawCont
  let target := (Icc a T × Icc R (2 * R)) × Torus2
  let qmap (p : Sparam) : target :=
    ((⟨p.1.1.1, p.2.1.1⟩, ⟨p.1.1.2, p.2.1.2⟩), torusProj p.1.2)
  have hqmap : Continuous qmap := by
    have hval : Continuous (fun p : Sparam => (p.1 : Hparam)) := continuous_subtype_val
    have hbval : Continuous (fun p : Sparam => p.1.1.1) :=
      continuous_fst.comp (continuous_fst.comp hval)
    have hsval : Continuous (fun p : Sparam => p.1.1.2) :=
      continuous_snd.comp (continuous_fst.comp hval)
    have hxval : Continuous (fun p : Sparam => torusProj p.1.2) :=
      torusProj_isOpenQuotientMap.continuous.comp (continuous_snd.comp hval)
    apply Continuous.prodMk
    · apply Continuous.prodMk
      · apply Continuous.subtype_mk
        · exact hbval
      · apply Continuous.subtype_mk
        · exact hsval
    · exact hxval
  have hqmap_surj : Function.Surjective qmap := by
    intro z
    obtain ⟨y, hy⟩ := torusProj_surjective z.2
    obtain ⟨x, hx, hproj⟩ := exists_lift_periodCube_rep y
    have hxPeriod : x ∈ lollipopPeriodCube := by
      rw [lollipopPeriodCube, Set.mem_univ_pi]
      change (0 : Cover) ≤ x ∧ x ≤ fun _ => 2 * Real.pi at hx
      intro i
      constructor
      · exact (Pi.le_def.mp hx.1) i
      · exact (Pi.le_def.mp hx.2) i
    refine ⟨⟨((z.1.1, z.1.2), x), ⟨⟨z.1.1.2, z.1.2.2⟩, hxPeriod⟩⟩, ?_⟩
    apply Prod.ext
    · apply Prod.ext
      · exact Subtype.ext rfl
      · exact Subtype.ext rfl
    · exact hproj.symm.trans hy
  letI : CompactSpace Sparam := isCompact_iff_compactSpace.mp hS
  letI : T2Space target := inferInstance
  have hqmap_quotient : Topology.IsQuotientMap qmap :=
    Topology.IsQuotientMap.of_surjective_continuous hqmap_surj hqmap
  let F : target → Y := fun p =>
    pairKernel (u (p.1.1 : ℝ))
      (fun y => q (p.1.1 : ℝ) y ((p.1.1 : ℝ) + (p.1.2 : ℝ)) p.2)
  have hFactor : (fun p : Sparam => F (qmap p)) = fun p => raw p.1 := by
    funext p
    rfl
  have hFcomp : Continuous (fun p : Sparam => F (qmap p)) := by
    simpa only [hFactor] using hRaw
  have hF : Continuous F := hqmap_quotient.continuous_iff.mpr hFcomp
  exact hF

end YangMillsGlobal

end
