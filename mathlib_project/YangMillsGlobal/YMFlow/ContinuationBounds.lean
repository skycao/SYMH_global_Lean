module

public import YangMillsGlobal.YMFlow.Curvature2d
public import YangMillsGlobal.YMFlow.FlatHeat.Comparison
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NoncommRing
import YangMillsGlobal.YMFlow.Bracket

/-!
# A priori estimates for smooth two-dimensional Yang--Mills flow

Metric compatibility of the covariant derivative gives the scalar Bochner
identity.  The scalar maximum principle then bounds curvature by its initial
spatial supremum, uniformly over all existing closed solution intervals.
-/

public section

open Set
open scoped ContDiff

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Spatial slices preserve the differentiability order of a joint lift,
including at a closed time face. -/
theorem contDiff_torus_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Torus2 → E} {I : Set ℝ} {m : ℕ∞ω}
    (hf : ContDiffOn ℝ m (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2))
      (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I) :
    ContDiff ℝ m (f t ∘ torusProj) :=
  hf.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht, mem_univ _⟩)

/-- Differentiating spatially costs one order on a closed time slab. -/
theorem contDiffOn_torusPartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Torus2 → E} {a b : ℝ} (hab : a < b) {m : ℕ∞ω}
    (hf : ContDiffOn ℝ (m + 1)
      (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2)) (Icc a b ×ˢ univ))
    (j : Fin 2) :
    ContDiffOn ℝ m
      (fun z : ℝ × (Fin 2 → ℝ) => torusPartial j (f z.1) (torusProj z.2))
      (Icc a b ×ˢ univ) := by
  let D := Icc a b ×ˢ (univ : Set (Fin 2 → ℝ))
  let w : ℝ × (Fin 2 → ℝ) := (0, Pi.single j 1)
  have hu : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have hdf : ContDiffOn ℝ m
      (fderivWithin ℝ (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2)) D) D :=
    hf.fderivWithin hu le_rfl
  apply ((ContinuousLinearMap.apply ℝ E w).contDiff.comp_contDiffOn hdf).congr
  rintro ⟨t, y⟩ hty
  have ht : t ∈ Icc a b := hty.1
  have hs := (contDiff_torus_slice hf ht).differentiable (by simp) y
  have hd := (hf.differentiableOn (by simp) (t, y) hty).hasFDerivWithinAt
  have hsp := hd.comp_hasFDerivAt y (hasFDerivAt_prodMk_right (𝕜 := ℝ) t y)
    (Filter.Eventually.of_forall (fun z => show (t, z) ∈ D from ⟨ht, mem_univ z⟩))
  change HasFDerivAt (f t ∘ torusProj) _ y at hsp
  rw [torusPartial_torusProj hs, hsp.fderiv]
  rfl

/-- Covariant differentiation costs one spatial differentiability order. -/
theorem contDiff_covD_bracket (S : YMHSetting n 𝔤 V)
    {A : Torus2 → OneFormVal 𝔤} {u : Torus2 → 𝔤} {m : ℕ∞ω}
    (hA : ContDiff ℝ m (A ∘ torusProj))
    (hu : ContDiff ℝ (m + 1) (u ∘ torusProj)) (j : Fin 2) :
    ContDiff ℝ m (covD S.bracket A j u ∘ torusProj) := by
  have hpartial : ContDiff ℝ m (torusPartial j u ∘ torusProj) := by
    have heq : torusPartial j u ∘ torusProj =
        fun y => fderiv ℝ (u ∘ torusProj) y (Pi.single j 1) :=
      funext fun y => torusPartial_torusProj (hu.differentiable (by simp) y) j
    rw [heq]
    have hfd : ContDiff ℝ m (fderiv ℝ (u ∘ torusProj)) :=
      contDiff_iff_contDiffAt.mpr fun _ => hu.contDiffAt.fderiv_right_succ
    exact (ContinuousLinearMap.apply ℝ 𝔤 (Pi.single j 1)).contDiff.comp hfd
  have hAj := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp hA
  exact hpartial.add
    ((S.bracket.toContinuousBilinearMap.contDiff.comp hAj).clm_apply
      (hu.of_le (by simp)))

/-- Covariant differentiation is compatible with the invariant inner product. -/
theorem torusPartial_inner_covD (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) {u v : Torus2 → 𝔤}
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) (hv : ContDiff ℝ 1 (v ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    torusPartial j (fun y => inner ℝ (u y) (v y)) x =
      inner ℝ (covD S.bracket A j u x) (v x) +
        inner ℝ (u x) (covD S.bracket A j v x) := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hu' := hu.differentiable (by simp) y
  have hv' := hv.differentiable (by simp) y
  have hinner : ContDiff ℝ 1 ((fun z => inner ℝ (u z) (v z)) ∘ torusProj) :=
    hu.inner ℝ hv
  rw [torusPartial_torusProj (hinner.differentiable (by simp) y),
    covD, covD, torusPartial_torusProj hu', torusPartial_torusProj hv']
  have hp := fderiv_inner_apply ℝ hu' hv' (Pi.single j 1)
  change fderiv ℝ ((fun z => inner ℝ (u z) (v z)) ∘ torusProj) y (Pi.single j 1) = _ at hp
  rw [hp, inner_add_left, inner_add_right, S.inner_bracket_left]
  simp only [Function.comp_apply]
  abel

/-- First derivative of the squared norm, in covariant form. -/
theorem torusPartial_norm_sq_covD (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) {u : Torus2 → 𝔤}
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) (j : Fin 2) (x : Torus2) :
    torusPartial j (fun y => ‖u y‖ ^ 2) x =
      2 * inner ℝ (u x) (covD S.bracket A j u x) := by
  simp_rw [← real_inner_self_eq_norm_sq]
  rw [torusPartial_inner_covD S A hu hu, real_inner_comm (covD S.bracket A j u x)]
  ring

/-- The diagonal spatial Bochner identity. -/
theorem torusPartial_twice_norm_sq_covD (S : YMHSetting n 𝔤 V)
    {A : Torus2 → OneFormVal 𝔤} {u : Torus2 → 𝔤}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 2 (u ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    torusPartial j (torusPartial j (fun y => ‖u y‖ ^ 2)) x =
      2 * inner ℝ (u x) (covD S.bracket A j (covD S.bracket A j u) x) +
        2 * ‖covD S.bracket A j u x‖ ^ 2 := by
  have hDu : ContDiff ℝ 1 (covD S.bracket A j u ∘ torusProj) :=
    contDiff_covD_bracket S hA hu j
  have heq : torusPartial j (fun y => ‖u y‖ ^ 2) =
      fun y => 2 * inner ℝ (u y) (covD S.bracket A j u y) :=
    funext fun y => torusPartial_norm_sq_covD S A (hu.of_le (by simp)) j y
  rw [heq]
  have hmul := torusPartial_const_mul_add
    (fun y => inner ℝ (u y) (covD S.bracket A j u y)) 2 0 j x
  simp only [add_zero] at hmul
  rw [hmul, torusPartial_inner_covD S A (hu.of_le (by simp)) hDu,
    real_inner_self_eq_norm_sq]
  ring

/-- The spatial Bochner identity for the frozen covariant Laplacian. -/
theorem torusLaplacian_norm_sq (S : YMHSetting n 𝔤 V)
    {A : Torus2 → OneFormVal 𝔤} {u : Torus2 → 𝔤}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 2 (u ∘ torusProj))
    (x : Torus2) :
    (∑ j : Fin 2, torusPartial j (torusPartial j (fun y => ‖u y‖ ^ 2)) x) =
      2 * inner ℝ (u x) (covLap S.bracket A u x) +
        2 * ∑ j : Fin 2, ‖covD S.bracket A j u x‖ ^ 2 := by
  simp_rw [torusPartial_twice_norm_sq_covD S hA hu]
  simp only [covLap, Fin.sum_univ_two, inner_add_right]
  ring

/-- The parabolic Bochner identity with an arbitrary actual time derivative. -/
theorem covariantBochner_norm_sq (S : YMHSetting n 𝔤 V)
    {A : Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → 𝔤} {v : Torus2 → 𝔤}
    {t : ℝ} (hA : ContDiff ℝ 1 (A ∘ torusProj))
    (hu : ContDiff ℝ 2 (u t ∘ torusProj))
    (hdt : ∀ x, HasDerivAt (fun s => u s x) (v x) t) (x : Torus2) :
    deriv (fun s => ‖u s x‖ ^ 2) t -
        (∑ j : Fin 2, torusPartial j (torusPartial j (fun y => ‖u t y‖ ^ 2)) x) =
      2 * inner ℝ (u t x) (v x - covLap S.bracket A (u t) x) -
        2 * ∑ j : Fin 2, ‖covD S.bracket A j (u t) x‖ ^ 2 := by
  rw [(hdt x).norm_sq.deriv, torusLaplacian_norm_sq S hA hu, inner_sub_right]
  ring

/-- Joint curvature smoothness follows from the actual connection smoothness. -/
theorem contDiffOn_curvature (S : YMHSetting n 𝔤 V) {a b : ℝ} (hab : a < b)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {m : ℕ∞ω}
    (hB : ContDiffOn ℝ (m + 1)
      (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ m
      (fun z : ℝ × (Fin 2 → ℝ) => curvature S (B z.1) (torusProj z.2) 0 1)
      (Icc a b ×ˢ univ) := by
  let p (j : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  have hcomp (j : Fin 2) : ContDiffOn ℝ (m + 1)
      (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2) j) (Icc a b ×ˢ univ) :=
    (p j).contDiff.comp_contDiffOn hB
  exact ((contDiffOn_torusPartial (f := fun s y => B s y 1) hab (hcomp 1) 0).sub
    (contDiffOn_torusPartial (f := fun s y => B s y 0) hab (hcomp 0) 1)).add
    ((S.bracket.toContinuousBilinearMap.contDiff.comp_contDiffOn
      ((hcomp 0).of_le (by simp))).clm_apply ((hcomp 1).of_le (by simp)))

/-- Squared curvature satisfies a scalar heat subsolution inequality. -/
theorem IsYMFlowOn.curvature_norm_sq_heat_le {S : YMHSetting n 𝔤 V} {a b : ℝ}
    (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc a b) B) {t : ℝ} (ht : t ∈ Ioo a b) (x : Torus2) :
    deriv (fun s => ‖curvature S (B s) x 0 1‖ ^ 2) t -
        (∑ j : Fin 2, torusPartial j (torusPartial j
          (fun y => ‖curvature S (B t) y 0 1‖ ^ 2)) x) ≤ 0 := by
  have htI : t ∈ interior (Icc a b) := by simpa only [interior_Icc] using ht
  have hA : ContDiff ℝ 1 (B t ∘ torusProj) :=
    contDiff_torus_slice (hB.1.of_le (by simp)) ⟨ht.1.le, ht.2.le⟩
  have hu : ContDiff ℝ 2 ((fun y => curvature S (B t) y 0 1) ∘ torusProj) :=
    contDiff_torus_slice (f := fun s y => curvature S (B s) y 0 1)
      (contDiffOn_curvature S hab (m := 2) (hB.1.of_le (by simp)))
      ⟨ht.1.le, ht.2.le⟩
  rw [covariantBochner_norm_sq S hA hu
    (fun y => hB.hasDerivAt_curvature htI y)]
  simp only [sub_self, inner_zero_right, mul_zero, zero_sub]
  exact neg_nonpos.mpr (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The curvature maximum estimate on an actual smooth flow, in squared norm. -/
theorem IsYMFlowOn.curvature_norm_sq_le {S : YMHSetting n 𝔤 V} {b M : ℝ}
    (hb : 0 < b) {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 b) B)
    (hzero : ∀ x, ‖curvature S (B 0) x 0 1‖ ^ 2 ≤ M) :
    ∀ t ∈ Icc 0 b, ∀ x, ‖curvature S (B t) x 0 1‖ ^ 2 ≤ M := by
  have hf : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => curvature S (B z.1) (torusProj z.2) 0 1)
      (Icc 0 b ×ˢ univ) :=
    contDiffOn_curvature S hb (by simpa using hB.1)
  intro t ht x
  have hh := scalarHeatComparison b 0 0 M
    (fun s y => ‖curvature S (B s) y 0 1‖ ^ 2) hb le_rfl le_rfl
    (hf.norm_sq ℝ) hzero (fun s hs y => by
      simpa using hB.curvature_norm_sq_heat_le hb hs y) t ht x
  simpa using hh

/-- The bound is chosen entirely from the initial datum and works on every
closed interval on which a smooth solution from that datum exists. -/
theorem exists_uniform_curvature_bound (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (hA : ContDiff ℝ 2 (A ∘ torusProj)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (b : ℝ) (B : ℝ → Torus2 → OneFormVal 𝔤),
      0 < b → IsYMFlowOn S (Icc 0 b) B → B 0 = A →
        ∀ t ∈ Icc 0 b, ∀ x, ‖curvature S (B t) x 0 1‖ ≤ M := by
  have hconst : ContDiffOn ℝ 2
      (fun z : ℝ × (Fin 2 → ℝ) => A (torusProj z.2)) (Icc 0 1 ×ˢ univ) :=
    hA.comp_contDiffOn contDiffOn_snd
  have hcurv : ContDiff ℝ 1 ((fun y => curvature S A y 0 1) ∘ torusProj) :=
    contDiff_torus_slice (f := fun _ y => curvature S A y 0 1)
      (contDiffOn_curvature S (a := 0) (b := 1) (B := fun _ => A) zero_lt_one
      (m := 1) hconst) (t := 0) ⟨le_rfl, zero_le_one⟩
  have hcont := continuous_of_continuous_comp_torusProj hcurv.continuous
  obtain ⟨N, hN⟩ := isCompact_univ.bddAbove_image hcont.norm.continuousOn
  let M := max N 0
  have hM : 0 ≤ M := le_max_right N 0
  have hbound (x : Torus2) : ‖curvature S A x 0 1‖ ≤ M :=
    (hN ⟨x, mem_univ x, rfl⟩).trans (le_max_left N 0)
  refine ⟨M, hM, ?_⟩
  intro b B hb hB hBA t ht x
  have hzero (y : Torus2) : ‖curvature S (B 0) y 0 1‖ ^ 2 ≤ M ^ 2 := by
    rw [hBA]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbound y) 2
  have hh := hB.curvature_norm_sq_le hb hzero t ht x
  nlinarith [norm_nonneg (curvature S (B t) x 0 1)]

private theorem continuation_partial_contDiff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Torus2 → E} {m : ℕ∞ω}
    (hu : ContDiff ℝ (m + 1) (u ∘ torusProj)) (j : Fin 2) :
    ContDiff ℝ m (torusPartial j u ∘ torusProj) := by
  have heq : torusPartial j u ∘ torusProj =
      fun y => fderiv ℝ (u ∘ torusProj) y (Pi.single j 1) :=
    funext fun y => torusPartial_torusProj (hu.differentiable (by simp) y) j
  rw [heq]
  have hfd : ContDiff ℝ m (fderiv ℝ (u ∘ torusProj)) :=
    contDiff_iff_contDiffAt.mpr fun _ => hu.contDiffAt.fderiv_right_succ
  exact (ContinuousLinearMap.apply ℝ E (Pi.single j 1)).contDiff.comp hfd

private theorem continuation_partial_add {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : Torus2 → E}
    (hu : Differentiable ℝ (u ∘ torusProj)) (hv : Differentiable ℝ (v ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    torusPartial j (fun y => u y + v y) x = torusPartial j u x + torusPartial j v x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hd := (hu y).hasFDerivAt.add (hv y).hasFDerivAt
  change HasFDerivAt ((fun y => u y + v y) ∘ torusProj) _ y at hd
  rw [torusPartial_torusProj hd.differentiableAt, torusPartial_torusProj (hu y),
    torusPartial_torusProj (hv y), hd.fderiv]
  rfl

private theorem continuation_partial_bracket (S : YMHSetting n 𝔤 V) {u v : Torus2 → 𝔤}
    (hu : Differentiable ℝ (u ∘ torusProj)) (hv : Differentiable ℝ (v ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    torusPartial j (fun y => S.bracket (u y) (v y)) x =
      S.bracket (u x) (torusPartial j v x) + S.bracket (torusPartial j u x) (v x) := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  let br := S.bracket.toContinuousBilinearMap
  have hd := (br.hasFDerivAt.comp y (hu y).hasFDerivAt).clm_apply (hv y).hasFDerivAt
  change HasFDerivAt ((fun y => S.bracket (u y) (v y)) ∘ torusProj) _ y at hd
  rw [torusPartial_torusProj hd.differentiableAt, torusPartial_torusProj (hu y),
    torusPartial_torusProj (hv y), hd.fderiv]
  rfl

private theorem continuation_partial_comm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Torus2 → E}
    (hu : ContDiff ℝ 2 (u ∘ torusProj)) (i j : Fin 2) (x : Torus2) :
    torusPartial i (torusPartial j u) x = torusPartial j (torusPartial i u) x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have heq (k : Fin 2) : torusPartial k u ∘ torusProj =
      fun z => fderiv ℝ (u ∘ torusProj) z (Pi.single k 1) :=
    funext fun z => torusPartial_torusProj (hu.differentiable (by simp) z) k
  have hd : DifferentiableAt ℝ (fderiv ℝ (u ∘ torusProj)) y :=
    (hu.contDiffAt.fderiv_right_succ (n := 1)).differentiableAt (by simp)
  have hder (k : Fin 2) : HasFDerivAt
      (fun z => fderiv ℝ (u ∘ torusProj) z (Pi.single k 1))
      ((ContinuousLinearMap.apply ℝ E (Pi.single k 1)).comp
        (fderiv ℝ (fderiv ℝ (u ∘ torusProj)) y)) y := by
    exact (ContinuousLinearMap.apply ℝ E (Pi.single k 1)).hasFDerivAt.comp y hd.hasFDerivAt
  rw [torusPartial_torusProj
      ((continuation_partial_contDiff (m := 1) hu j).differentiable (by simp) y),
    torusPartial_torusProj
      ((continuation_partial_contDiff (m := 1) hu i).differentiable (by simp) y),
    heq j, heq i, (hder j).fderiv, (hder i).fderiv]
  exact (hu.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

/-- The Jacobi identity in the form needed for covariant commutators. -/
theorem YMHSetting.bracket_jacobi_sub (S : YMHSetting n 𝔤 V) (u v w : 𝔤) :
    S.bracket u (S.bracket v w) - S.bracket v (S.bracket u w) =
      S.bracket (S.bracket u v) w := by
  apply S.ι_injective
  simp only [map_sub, S.ι_bracket]
  noncomm_ring

/-- The commutator of two covariant derivatives is the curvature action. -/
theorem covD_commutator (S : YMHSetting n 𝔤 V)
    {A : Torus2 → OneFormVal 𝔤} {u : Torus2 → 𝔤}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 2 (u ∘ torusProj))
    (i j : Fin 2) (x : Torus2) :
    covD S.bracket A i (covD S.bracket A j u) x -
      covD S.bracket A j (covD S.bracket A i u) x =
        S.bracket (curvature S A x i j) (u x) := by
  have hAj (k : Fin 2) : Differentiable ℝ ((fun y => A y k) ∘ torusProj) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) k).contDiff.comp hA).differentiable (by simp)
  have hud := hu.differentiable (by simp)
  have hpd (k : Fin 2) : Differentiable ℝ (torusPartial k u ∘ torusProj) :=
    (continuation_partial_contDiff (m := 1) hu k).differentiable (by simp)
  have hbr (k : Fin 2) : Differentiable ℝ
      ((fun y => S.bracket (A y k) (u y)) ∘ torusProj) :=
    (S.bracket.toContinuousBilinearMap.differentiable.comp (hAj k)).clm_apply hud
  unfold covD
  rw [continuation_partial_add (hpd j) (hbr j),
    continuation_partial_add (hpd i) (hbr i),
    continuation_partial_bracket S (hAj j) hud,
    continuation_partial_bracket S (hAj i) hud,
    continuation_partial_comm hu i j]
  simp only [curvature, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  have hj := S.bracket_jacobi_sub (A x i) (A x j) (u x)
  rw [← hj]
  abel

private theorem continuation_hasDerivAt_time {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × (Fin 2 → ℝ) → E} {t : ℝ} {y : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f (t, y)) :
    HasDerivAt (fun s => f (s, y)) (fderiv ℝ f (t, y) (1, 0)) t :=
  hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))

/-- Joint smoothness interchanges time differentiation and spatial partials
at an interior time. -/
theorem hasDerivAt_torusPartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} {u : ℝ → Torus2 → E} {t : ℝ} (ht : t ∈ interior I)
    (hu : ContDiffOn ℝ 2
      (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2)) (I ×ˢ univ))
    {v : Torus2 → E} (hv : ∀ x, HasDerivAt (fun s => u s x) (v x) t)
    (x : Torus2) (j : Fin 2) :
    HasDerivAt (fun s => torusPartial j (u s) x) (torusPartial j v x) t := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  let f : ℝ × (Fin 2 → ℝ) → E := fun z => u z.1 (torusProj z.2)
  let e : ℝ × (Fin 2 → ℝ) := (1, 0)
  let w : ℝ × (Fin 2 → ℝ) := (0, Pi.single j 1)
  have hf (s : ℝ) (hs : s ∈ interior I) (z : Fin 2 → ℝ) : ContDiffAt ℝ 2 f (s, z) := by
    apply (hu.mono (prod_mono interior_subset (Subset.rfl))).contDiffAt
    exact (isOpen_interior.prod isOpen_univ).mem_nhds ⟨hs, mem_univ z⟩
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) (t, y) :=
    ((hf t ht y).fderiv_right_succ (n := 1)).differentiableAt (by simp)
  have htime : HasDerivAt (fun s => fderiv ℝ f (s, y) w)
      (fderiv ℝ (fderiv ℝ f) (t, y) e w) t :=
    (ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp_hasDerivAt t
      (continuation_hasDerivAt_time hdf)
  have hspace : HasFDerivAt (fun z => fderiv ℝ f (t, z) e)
      (((ContinuousLinearMap.apply ℝ E e).comp (fderiv ℝ (fderiv ℝ f) (t, y))).comp
        (ContinuousLinearMap.inr ℝ ℝ (Fin 2 → ℝ))) y :=
    (ContinuousLinearMap.apply ℝ E e).hasFDerivAt.comp y
      (hdf.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) t y))
  have heq (z : Fin 2 → ℝ) : (v ∘ torusProj) z = fderiv ℝ f (t, z) e :=
    (hv (torusProj z)).unique
      (continuation_hasDerivAt_time ((hf t ht z).differentiableAt (by simp)))
  have hdx : torusPartial j v (torusProj y) = fderiv ℝ (fderiv ℝ f) (t, y) w e := by
    have hdiff : DifferentiableAt ℝ (v ∘ torusProj) y := by
      rw [funext heq]
      exact hspace.differentiableAt
    rw [torusPartial_torusProj hdiff, funext heq, hspace.fderiv]
    rfl
  rw [hdx, (hf t ht y).isSymmSndFDerivAt (by simp) |>.eq w e]
  apply htime.congr_of_eventuallyEq
  filter_upwards [isOpen_interior.mem_nhds ht] with s hs
  have hdiff : DifferentiableAt ℝ f (s, y) := (hf s hs y).differentiableAt (by simp)
  have hslice := hdiff.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) s y)
  change HasFDerivAt (u s ∘ torusProj) _ y at hslice
  rw [torusPartial_torusProj hslice.differentiableAt, hslice.fderiv]
  rfl

/-- Time differentiation of a covariant derivative along an actual flow. -/
theorem IsYMFlowOn.hasDerivAt_covD {S : YMHSetting n 𝔤 V} {I : Set ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S I B)
    {t : ℝ} (ht : t ∈ interior I) {u : ℝ → Torus2 → 𝔤} {v : Torus2 → 𝔤}
    (hu : ContDiffOn ℝ 2
      (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2)) (I ×ˢ univ))
    (hv : ∀ x, HasDerivAt (fun s => u s x) (v x) t) (j : Fin 2) (x : Torus2) :
    HasDerivAt (fun s => covD S.bracket (B s) j (u s) x)
      (covD S.bracket (B t) j v x +
        S.bracket (-covDivCurvature S (B t) x j) (u t x)) t := by
  let p := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  have hBj := p.hasFDerivAt.comp_hasDerivAt t (hB.2 t ht x)
  have hpart := hasDerivAt_torusPartial ht hu hv x j
  let br := S.bracket.toContinuousBilinearMap
  have hbr := ((br.hasFDerivAt.comp t hBj.hasFDerivAt).clm_apply
    (hv x).hasFDerivAt).hasDerivAt
  have hh := hpart.add hbr
  change HasDerivAt (fun s => covD S.bracket (B s) j (u s) x) _ t at hh
  convert hh using 1
  change torusPartial j v x + S.bracket (B t x j) (v x) +
    S.bracket (-covDivCurvature S (B t) x j) (u t x) = _
  simp [br, p, Function.comp_apply]
  abel

private theorem continuation_covD_add (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) {u v : Torus2 → 𝔤}
    (hu : Differentiable ℝ (u ∘ torusProj)) (hv : Differentiable ℝ (v ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    covD S.bracket A j (fun y => u y + v y) x =
      covD S.bracket A j u x + covD S.bracket A j v x := by
  simp only [covD, continuation_partial_add hu hv, map_add]
  abel

/-- The covariant derivative obeys the bracket Leibniz rule. -/
theorem covD_bracket_leibniz (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) {u v : Torus2 → 𝔤}
    (hu : Differentiable ℝ (u ∘ torusProj)) (hv : Differentiable ℝ (v ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    covD S.bracket A j (fun y => S.bracket (u y) (v y)) x =
      S.bracket (covD S.bracket A j u x) (v x) +
        S.bracket (u x) (covD S.bracket A j v x) := by
  have hj := S.bracket_jacobi_sub (A x j) (u x) (v x)
  simp only [covD, continuation_partial_bracket S hu hv, map_add,
    LinearMap.add_apply]
  rw [← hj]
  abel

theorem contDiff_curvature (S : YMHSetting n 𝔤 V) {A : Torus2 → OneFormVal 𝔤}
    {m : ℕ∞ω} (hA : ContDiff ℝ (m + 1) (A ∘ torusProj)) (i j : Fin 2) :
    ContDiff ℝ m ((fun x => curvature S A x i j) ∘ torusProj) := by
  have hcomp (k : Fin 2) : ContDiff ℝ (m + 1) ((fun x => A x k) ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) k).contDiff.comp hA
  exact ((continuation_partial_contDiff (hcomp j) i).sub
    (continuation_partial_contDiff (hcomp i) j)).add
    ((S.bracket.toContinuousBilinearMap.contDiff.comp
      ((hcomp i).of_le (by simp))).clm_apply ((hcomp j).of_le (by simp)))

/-- The spatial Laplacian commutator, with all lower-order curvature terms
displayed explicitly. -/
theorem covD_covLap_commutator (S : YMHSetting n 𝔤 V)
    {A : Torus2 → OneFormVal 𝔤} {u : Torus2 → 𝔤}
    (hA : ContDiff ℝ 2 (A ∘ torusProj)) (hu : ContDiff ℝ 3 (u ∘ torusProj))
    (i : Fin 2) (x : Torus2) :
    covD S.bracket A i (covLap S.bracket A u) x -
      covLap S.bracket A (covD S.bracket A i u) x =
        ∑ j : Fin 2,
          (S.bracket (covD S.bracket A j (fun y => curvature S A y i j) x) (u x) +
            (2 : ℝ) • S.bracket (curvature S A x i j) (covD S.bracket A j u x)) := by
  have hA1 : ContDiff ℝ 1 (A ∘ torusProj) := hA.of_le (by norm_num)
  have hu2 : ContDiff ℝ 2 (u ∘ torusProj) := hu.of_le (by norm_num)
  have hDu (j : Fin 2) : ContDiff ℝ 2 (covD S.bracket A j u ∘ torusProj) :=
    contDiff_covD_bracket S hA hu j
  have hDDu (j k : Fin 2) : ContDiff ℝ 1
      (covD S.bracket A j (covD S.bracket A k u) ∘ torusProj) :=
    contDiff_covD_bracket S hA1 (hDu k) j
  have hF (j : Fin 2) : ContDiff ℝ 1
      ((fun y => curvature S A y i j) ∘ torusProj) := contDiff_curvature S hA i j
  have hbr (j : Fin 2) : ContDiff ℝ 1
      ((fun y => S.bracket (curvature S A y i j) (u y)) ∘ torusProj) :=
    (S.bracket.toContinuousBilinearMap.contDiff.comp (hF j)).clm_apply
      (hu.of_le (by norm_num))
  have hcomm (j : Fin 2) :
      covD S.bracket A i (covD S.bracket A j (covD S.bracket A j u)) x -
        covD S.bracket A j (covD S.bracket A j (covD S.bracket A i u)) x =
          S.bracket (covD S.bracket A j (fun y => curvature S A y i j) x) (u x) +
            (2 : ℝ) • S.bracket (curvature S A x i j) (covD S.bracket A j u x) := by
    have heq : covD S.bracket A i (covD S.bracket A j u) =
        fun y => covD S.bracket A j (covD S.bracket A i u) y +
          S.bracket (curvature S A y i j) (u y) :=
      funext fun y => (eq_add_of_sub_eq (covD_commutator S hA1 hu2 i j y)).trans
        (add_comm _ _)
    have hh := covD_commutator S hA1 (hDu j) i j x
    rw [heq, continuation_covD_add S A
      ((hDDu j i).differentiable (by simp)) ((hbr j).differentiable (by simp)),
      covD_bracket_leibniz S A ((hF j).differentiable (by simp))
        (hu.differentiable (by simp))] at hh
    rw [eq_add_of_sub_eq hh, two_smul]
    abel
  have hlap : covLap S.bracket A u = fun y =>
      covD S.bracket A 0 (covD S.bracket A 0 u) y +
        covD S.bracket A 1 (covD S.bracket A 1 u) y := by
    funext y
    simp only [covLap, Fin.sum_univ_two]
  rw [hlap]
  simp only [covLap, Fin.sum_univ_two]
  rw [continuation_covD_add S A ((hDDu 0 0).differentiable (by simp))
    ((hDDu 1 1).differentiable (by simp))]
  calc
    _ = (covD S.bracket A i (covD S.bracket A 0 (covD S.bracket A 0 u)) x -
          covD S.bracket A 0 (covD S.bracket A 0 (covD S.bracket A i u)) x) +
        (covD S.bracket A i (covD S.bracket A 1 (covD S.bracket A 1 u)) x -
          covD S.bracket A 1 (covD S.bracket A 1 (covD S.bracket A i u)) x) := by abel
    _ = _ := by rw [hcomm 0, hcomm 1]

private theorem continuation_covD_neg (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (u : Torus2 → 𝔤) (j : Fin 2) (x : Torus2) :
    covD S.bracket A j (fun y => -u y) x = -covD S.bracket A j u x := by
  simp [covD, torusPartial, deriv.fun_neg, add_comm]

theorem covDivCurvature_eq_sum (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (x : Torus2) (i : Fin 2) :
    covDivCurvature S A x i =
      ∑ j : Fin 2, covD S.bracket A j (fun y => curvature S A y i j) x := by
  change -(∑ j : Fin 2, covD S.bracket A j (fun y => curvature S A y j i) x) = _
  have heq (j : Fin 2) : covD S.bracket A j (fun y => curvature S A y j i) x =
      -covD S.bracket A j (fun y => curvature S A y i j) x := by
    rw [show (fun y => curvature S A y j i) = (fun y => -curvature S A y i j)
      from funext fun y => curvature_swap S A y i j]
    exact continuation_covD_neg S A _ j x
  simp_rw [heq]
  rw [Finset.sum_neg_distrib, neg_neg]

/-- Commuting a forced covariant heat equation with one covariant derivative.
The connection time derivative cancels the differentiated-curvature terms. -/
theorem IsYMFlowOn.hasDerivAt_covD_forcedHeat {S : YMHSetting n 𝔤 V} {a b : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a b) B)
    {t : ℝ} (ht : t ∈ Ioo a b) {u : ℝ → Torus2 → 𝔤} {g : Torus2 → 𝔤}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2)) (Icc a b ×ˢ univ))
    (hg : ContDiff ℝ 1 (g ∘ torusProj))
    (hdt : ∀ x, HasDerivAt (fun s => u s x)
      (covLap S.bracket (B t) (u t) x + g x) t) (i : Fin 2) (x : Torus2) :
    HasDerivAt (fun s => covD S.bracket (B s) i (u s) x)
      (covLap S.bracket (B t) (covD S.bracket (B t) i (u t)) x +
        covD S.bracket (B t) i g x +
          (2 : ℝ) • ∑ j : Fin 2,
            S.bracket (curvature S (B t) x i j) (covD S.bracket (B t) j (u t) x)) t := by
  have htI : t ∈ interior (Icc a b) := by simpa only [interior_Icc] using ht
  have hA : ContDiff ℝ 2 (B t ∘ torusProj) :=
    contDiff_torus_slice (hB.1.of_le (by simp)) ⟨ht.1.le, ht.2.le⟩
  have hu3 : ContDiff ℝ 3 (u t ∘ torusProj) :=
    contDiff_torus_slice (hu.of_le (by simp)) ⟨ht.1.le, ht.2.le⟩
  have hDu (j : Fin 2) : ContDiff ℝ 2 (covD S.bracket (B t) j (u t) ∘ torusProj) :=
    contDiff_covD_bracket S hA hu3 j
  have hDDu (j : Fin 2) : ContDiff ℝ 1
      (covD S.bracket (B t) j (covD S.bracket (B t) j (u t)) ∘ torusProj) :=
    contDiff_covD_bracket S (hA.of_le (by norm_num)) (hDu j) j
  have hlap : ContDiff ℝ 1 (covLap S.bracket (B t) (u t) ∘ torusProj) := by
    simpa only [Function.comp_def, covLap, Fin.sum_univ_two] using (hDDu 0).add (hDDu 1)
  have hh := hB.hasDerivAt_covD htI (hu.of_le (by simp)) hdt i x
  convert hh using 1
  rw [continuation_covD_add S (B t) (hlap.differentiable (by simp))
    (hg.differentiable (by simp)),
    eq_add_of_sub_eq (covD_covLap_commutator S hA hu3 i x), covDivCurvature_eq_sum]
  simp only [Fin.sum_univ_two, map_add, map_neg, LinearMap.add_apply,
    LinearMap.neg_apply, two_smul]
  abel

/-- Evolution of the first covariant derivatives of the spatial curvature. -/
theorem IsYMFlowOn.hasDerivAt_covD_curvature {S : YMHSetting n 𝔤 V} {a b : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a b) B)
    {t : ℝ} (ht : t ∈ Ioo a b) (i : Fin 2) (x : Torus2) :
    HasDerivAt (fun s => covD S.bracket (B s) i (fun y => curvature S (B s) y 0 1) x)
      (covLap S.bracket (B t) (covD S.bracket (B t) i
        (fun y => curvature S (B t) y 0 1)) x +
          (2 : ℝ) • ∑ j : Fin 2, S.bracket (curvature S (B t) x i j)
            (covD S.bracket (B t) j (fun y => curvature S (B t) y 0 1) x)) t := by
  have hab : a < b := ht.1.trans ht.2
  have htI : t ∈ interior (Icc a b) := by simpa only [interior_Icc] using ht
  have hf : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => curvature S (B z.1) (torusProj z.2) 0 1)
      (Icc a b ×ˢ univ) :=
    contDiffOn_curvature S hab (by simpa using hB.1)
  have hh := hB.hasDerivAt_covD_forcedHeat ht hf
    (g := fun _ => 0) contDiff_const
    (fun y => by simpa only [add_zero] using hB.hasDerivAt_curvature htI y) i x
  simpa only [covD, torusPartial, deriv_const, map_zero, zero_add, add_zero] using hh

theorem contDiffOn_covD_bracket (S : YMHSetting n 𝔤 V) {a b : ℝ} (hab : a < b)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → 𝔤} {m : ℕ∞ω}
    (hB : ContDiffOn ℝ m
      (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) (Icc a b ×ˢ univ))
    (hu : ContDiffOn ℝ (m + 1)
      (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2)) (Icc a b ×ˢ univ))
    (j : Fin 2) : ContDiffOn ℝ m
      (fun z : ℝ × (Fin 2 → ℝ) => covD S.bracket (B z.1) j (u z.1) (torusProj z.2))
      (Icc a b ×ˢ univ) := by
  have hBj : ContDiffOn ℝ m
      (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2) j) (Icc a b ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp_contDiffOn hB
  exact (contDiffOn_torusPartial hab hu j).add
    ((S.bracket.toContinuousBilinearMap.contDiff.comp_contDiffOn hBj).clm_apply
      (hu.of_le (by simp)))

private theorem continuation_partial_sum {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ι → Torus2 → E}
    (hu : ∀ i, Differentiable ℝ (u i ∘ torusProj)) (j : Fin 2) (x : Torus2) :
    torusPartial j (fun y => ∑ i, u i y) x = ∑ i, torusPartial j (u i) x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hsum : HasFDerivAt ((fun z => ∑ i, u i z) ∘ torusProj)
      (∑ i, fderiv ℝ (u i ∘ torusProj) y) y :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (hu i y).hasFDerivAt
  rw [torusPartial_torusProj hsum.differentiableAt, hsum.fderiv]
  simp only [sum_apply]
  exact Finset.sum_congr rfl fun i _ => (torusPartial_torusProj (hu i y) j).symm

private theorem continuation_partial_twice_sum {ι : Type*} [Fintype ι]
    {u : ι → Torus2 → ℝ} (hu : ∀ i, ContDiff ℝ 2 (u i ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    torusPartial j (torusPartial j (fun y => ∑ i, u i y)) x =
      ∑ i, torusPartial j (torusPartial j (u i)) x := by
  have heq : torusPartial j (fun y => ∑ i, u i y) =
      fun y => ∑ i, torusPartial j (u i) y :=
    funext fun y => continuation_partial_sum (fun i => (hu i).differentiable (by simp)) j y
  rw [heq]
  exact continuation_partial_sum
    (fun i => (continuation_partial_contDiff (m := 1) (hu i) j).differentiable (by simp)) j x

/-- Summed Bochner inequality; the omitted terms are the nonnegative
dissipation squares. -/
theorem covariantBochner_sum_le (S : YMHSetting n 𝔤 V) {ι : Type*} [Fintype ι]
    {A : Torus2 → OneFormVal 𝔤} {u : ι → ℝ → Torus2 → 𝔤}
    {v : ι → Torus2 → 𝔤} {t : ℝ}
    (hA : ContDiff ℝ 1 (A ∘ torusProj))
    (hu : ∀ i, ContDiff ℝ 2 (u i t ∘ torusProj))
    (hdt : ∀ i x, HasDerivAt (fun s => u i s x) (v i x) t) (x : Torus2) :
    deriv (fun s => ∑ i, ‖u i s x‖ ^ 2) t -
        (∑ j : Fin 2, torusPartial j (torusPartial j (fun y => ∑ i, ‖u i t y‖ ^ 2)) x) ≤
      2 * ∑ i, inner ℝ (u i t x) (v i x - covLap S.bracket A (u i t) x) := by
  have hd : HasDerivAt (fun s => ∑ i, ‖u i s x‖ ^ 2)
      (∑ i, 2 * inner ℝ (u i t x) (v i x)) t :=
    HasDerivAt.fun_sum fun i _ => (hdt i x).norm_sq
  rw [hd.deriv]
  simp_rw [continuation_partial_twice_sum (u := fun i y => ‖u i t y‖ ^ 2)
    (fun i => (hu i).norm_sq ℝ)]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [torusLaplacian_norm_sq S hA (hu i), inner_sub_right]
  have hdiss : 0 ≤ ∑ j : Fin 2, ‖covD S.bracket A j (u i t) x‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- Operator-norm bound for the invariant bilinear bracket. -/
theorem norm_bracket_le (S : YMHSetting n 𝔤 V) (u v : 𝔤) :
    ‖S.bracket u v‖ ≤ ‖S.bracket.toContinuousBilinearMap‖ * ‖u‖ * ‖v‖ := by
  let br := S.bracket.toContinuousBilinearMap
  calc
    _ ≤ ‖br u‖ * ‖v‖ := (br u).le_opNorm v
    _ ≤ _ := mul_le_mul_of_nonneg_right (br.le_opNorm u) (norm_nonneg v)

/-- Squared norm of the first covariant derivatives of the spatial curvature. -/
@[expose] noncomputable def curvatureGradEnergy (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (x : Torus2) : ℝ :=
  ∑ i : Fin 2, ‖covD S.bracket A i (fun y => curvature S A y 0 1) x‖ ^ 2

theorem contDiffOn_curvatureGradEnergy (S : YMHSetting n 𝔤 V) {a b : ℝ} (hab : a < b)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => curvatureGradEnergy S (B z.1) (torusProj z.2))
      (Icc a b ×ˢ univ) := by
  have hf : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => curvature S (B z.1) (torusProj z.2) 0 1)
      (Icc a b ×ˢ univ) := contDiffOn_curvature S hab (by simpa using hB)
  have hw (i : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => covD S.bracket (B z.1) i
        (fun y => curvature S (B z.1) y 0 1) (torusProj z.2)) (Icc a b ×ˢ univ) :=
    contDiffOn_covD_bracket S hab (u := fun s y => curvature S (B s) y 0 1)
      hB (by simpa using hf) i
  simp only [curvatureGradEnergy, Fin.sum_univ_two]
  exact ((hw 0).norm_sq ℝ).add ((hw 1).norm_sq ℝ)

private theorem continuation_curvature_component_bound (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (x : Torus2) {M : ℝ} (hM : 0 ≤ M)
    (hF : ‖curvature S A x 0 1‖ ≤ M) (i j : Fin 2) : ‖curvature S A x i j‖ ≤ M := by
  fin_cases i <;> fin_cases j
  · simpa only [curvature_self, norm_zero] using hM
  · exact hF
  · change ‖curvature S A x 1 0‖ ≤ M
    rw [curvature_swap S A x 0 1, norm_neg]
    exact hF
  · simpa only [curvature_self, norm_zero] using hM

private theorem continuation_grad_heat_le {S : YMHSetting n 𝔤 V} {a b M : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a b) B)
    {t : ℝ} (ht : t ∈ Ioo a b) (hM : 0 ≤ M)
    (hF : ∀ x, ‖curvature S (B t) x 0 1‖ ≤ M) (x : Torus2) :
    deriv (fun s => curvatureGradEnergy S (B s) x) t -
        (∑ j : Fin 2, torusPartial j (torusPartial j (curvatureGradEnergy S (B t))) x) ≤
      (8 * ‖S.bracket.toContinuousBilinearMap‖ * M) * curvatureGradEnergy S (B t) x := by
  let w (i : Fin 2) (s : ℝ) (y : Torus2) :=
    covD S.bracket (B s) i (fun z => curvature S (B s) z 0 1) y
  let K := ‖S.bracket.toContinuousBilinearMap‖ * M
  have hK : 0 ≤ K := mul_nonneg (norm_nonneg _) hM
  have hA : ContDiff ℝ 1 (B t ∘ torusProj) :=
    contDiff_torus_slice (hB.1.of_le (by simp)) ⟨ht.1.le, ht.2.le⟩
  have hf : ContDiff ℝ 3 ((fun y => curvature S (B t) y 0 1) ∘ torusProj) :=
    contDiff_curvature S ((contDiff_torus_slice hB.1 ⟨ht.1.le, ht.2.le⟩).of_le (by simp)) 0 1
  have hw (i : Fin 2) : ContDiff ℝ 2 (w i t ∘ torusProj) :=
    contDiff_covD_bracket S
      ((contDiff_torus_slice hB.1 ⟨ht.1.le, ht.2.le⟩).of_le (by simp)) hf i
  have hh := covariantBochner_sum_le S (u := w)
    (v := fun i y => covLap S.bracket (B t) (w i t) y +
      (2 : ℝ) • ∑ j : Fin 2, S.bracket (curvature S (B t) y i j) (w j t y)) hA hw
    (fun i y => hB.hasDerivAt_covD_curvature ht i y) x
  change deriv (fun s => curvatureGradEnergy S (B s) x) t -
    (∑ j : Fin 2, torusPartial j (torusPartial j (curvatureGradEnergy S (B t))) x) ≤ _ at hh
  simp only [add_sub_cancel_left, inner_smul_right, inner_sum] at hh
  have hpoint (i j : Fin 2) : inner ℝ (w i t x)
      (S.bracket (curvature S (B t) x i j) (w j t x)) ≤ K * ‖w i t x‖ * ‖w j t x‖ := by
    calc
      _ ≤ ‖w i t x‖ * ‖S.bracket (curvature S (B t) x i j) (w j t x)‖ :=
        real_inner_le_norm _ _
      _ ≤ ‖w i t x‖ * (‖S.bracket.toContinuousBilinearMap‖ * M * ‖w j t x‖) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact (norm_bracket_le S _ _).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (continuation_curvature_component_bound S (B t) x hM (hF x) i j)
              (norm_nonneg _)) (norm_nonneg _))
      _ = _ := by dsimp [K]; ring
  have hs := mul_nonneg hK (sq_nonneg (‖w 0 t x‖ - ‖w 1 t x‖))
  have hr : 2 * ∑ i : Fin 2,
      2 * ∑ j : Fin 2, inner ℝ (w i t x)
        (S.bracket (curvature S (B t) x i j) (w j t x)) ≤
      (8 * ‖S.bracket.toContinuousBilinearMap‖ * M) * curvatureGradEnergy S (B t) x := by
    simp only [Fin.sum_univ_two, curvatureGradEnergy]
    change 2 * (2 * (_ + _) + 2 * (_ + _)) ≤
      8 * ‖S.bracket.toContinuousBilinearMap‖ * M * (‖w 0 t x‖ ^ 2 + ‖w 1 t x‖ ^ 2)
    nlinarith [hpoint 0 0, hpoint 0 1, hpoint 1 0, hpoint 1 1]
  exact hh.trans hr

/-- A first-covariant-derivative bound chosen from the datum and time horizon,
uniformly over all existing smooth solutions. -/
theorem exists_uniform_curvature_gradient_bound (S : YMHSetting n 𝔤 V)
    (H : ℝ) (A : Torus2 → OneFormVal 𝔤) (_hH : 0 < H)
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (b : ℝ) (B : ℝ → Torus2 → OneFormVal 𝔤),
      0 < b → b ≤ H → IsYMFlowOn S (Icc 0 b) B → B 0 = A →
        ∀ t ∈ Icc 0 b, ∀ x, ∀ i : Fin 2,
          ‖covD S.bracket (B t) i (fun y => curvature S (B t) y 0 1) x‖ ≤ M := by
  obtain ⟨M₀, hM₀, hFbound⟩ := exists_uniform_curvature_bound S A (hA.of_le (by simp))
  have hqA : ContDiff ℝ (⊤ : ℕ∞) (curvatureGradEnergy S A ∘ torusProj) := by
    have hconst : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z : ℝ × (Fin 2 → ℝ) => A (torusProj z.2)) (Icc 0 1 ×ˢ univ) :=
      hA.comp_contDiffOn contDiffOn_snd
    exact contDiff_torus_slice (f := fun _ => curvatureGradEnergy S A)
      (contDiffOn_curvatureGradEnergy S (B := fun _ => A) zero_lt_one hconst)
      (t := 0) ⟨le_rfl, zero_le_one⟩
  have hqcont := continuous_of_continuous_comp_torusProj hqA.continuous
  obtain ⟨N, hN⟩ := isCompact_univ.bddAbove_image hqcont.continuousOn
  let E₀ := max N 0
  let c := 8 * ‖S.bracket.toContinuousBilinearMap‖ * M₀
  have hE₀ : 0 ≤ E₀ := le_max_right N 0
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) hM₀
  let L := Real.exp (c * H) * E₀
  have hL : 0 ≤ L := mul_nonneg (Real.exp_pos _).le hE₀
  refine ⟨L + 1, by linarith, ?_⟩
  intro b B hb hbH hB hBA t ht x i
  have hzero (y : Torus2) : curvatureGradEnergy S (B 0) y ≤ E₀ := by
    rw [hBA]
    exact (hN ⟨y, mem_univ y, rfl⟩).trans (le_max_left N 0)
  have hineq (s : ℝ) (hs : s ∈ Ioo 0 b) (y : Torus2) :
      deriv (fun r => curvatureGradEnergy S (B r) y) s -
          (∑ j : Fin 2, torusPartial j (torusPartial j (curvatureGradEnergy S (B s))) y) ≤
        c * curvatureGradEnergy S (B s) y + 0 := by
    simpa only [add_zero] using continuation_grad_heat_le hB hs hM₀
      (fun z => hFbound b B hb hB hBA s ⟨hs.1.le, hs.2.le⟩ z) y
  have hh := scalarHeatComparison b c 0 E₀ (fun s => curvatureGradEnergy S (B s))
    hb hc le_rfl (contDiffOn_curvatureGradEnergy S hb hB.1) hzero hineq t ht x
  have hqle : curvatureGradEnergy S (B t) x ≤ L := by
    have hexp : Real.exp (c * t) ≤ Real.exp (c * H) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.2.trans hbH) hc)
    have hmul := mul_le_mul_of_nonneg_right hexp hE₀
    simpa only [zero_mul, add_zero] using hh.trans (by simpa only [zero_mul, add_zero] using hmul)
  have hi : ‖covD S.bracket (B t) i (fun y => curvature S (B t) y 0 1) x‖ ^ 2 ≤
      curvatureGradEnergy S (B t) x := by
    unfold curvatureGradEnergy
    exact Finset.single_le_sum
      (f := fun j : Fin 2 =>
        ‖covD S.bracket (B t) j (fun y => curvature S (B t) y 0 1) x‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hn := norm_nonneg (covD S.bracket (B t) i (fun y => curvature S (B t) y 0 1) x)
  nlinarith only [hi, hqle, hL, hn]

private theorem continuation_covD_two_smul (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) {u : Torus2 → 𝔤}
    (hu : Differentiable ℝ (u ∘ torusProj)) (j : Fin 2) (x : Torus2) :
    covD S.bracket A j (fun y => (2 : ℝ) • u y) x =
      (2 : ℝ) • covD S.bracket A j u x := by
  simp only [two_smul]
  exact continuation_covD_add S A hu hu j x

/-- The twice-commuted curvature equation. -/
theorem IsYMFlowOn.hasDerivAt_covD_covD_curvature {S : YMHSetting n 𝔤 V} {a b : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a b) B)
    {t : ℝ} (ht : t ∈ Ioo a b) (i k : Fin 2) (x : Torus2) :
    HasDerivAt (fun s => covD S.bracket (B s) i
      (covD S.bracket (B s) k (fun y => curvature S (B s) y 0 1)) x)
      (covLap S.bracket (B t)
        (covD S.bracket (B t) i (covD S.bracket (B t) k
          (fun y => curvature S (B t) y 0 1))) x +
        (2 : ℝ) • ∑ j : Fin 2,
          (S.bracket (covD S.bracket (B t) i (fun y => curvature S (B t) y k j) x)
            (covD S.bracket (B t) j (fun y => curvature S (B t) y 0 1) x) +
           S.bracket (curvature S (B t) x k j)
            (covD S.bracket (B t) i (covD S.bracket (B t) j
              (fun y => curvature S (B t) y 0 1)) x) +
           S.bracket (curvature S (B t) x i j)
            (covD S.bracket (B t) j (covD S.bracket (B t) k
              (fun y => curvature S (B t) y 0 1)) x))) t := by
  have hab : a < b := ht.1.trans ht.2
  let f (s : ℝ) (y : Torus2) := curvature S (B s) y 0 1
  let w (j : Fin 2) (s : ℝ) := covD S.bracket (B s) j (f s)
  let r (j : Fin 2) (y : Torus2) := S.bracket (curvature S (B t) y k j) (w j t y)
  have hf : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2)) (Icc a b ×ˢ univ) :=
    contDiffOn_curvature S hab (by simpa using hB.1)
  have hw (j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => w j z.1 (torusProj z.2)) (Icc a b ×ˢ univ) :=
    contDiffOn_covD_bracket S hab (u := f) hB.1 (by simpa using hf) j
  have hAsp : ContDiff ℝ 2 (B t ∘ torusProj) :=
    (contDiff_torus_slice hB.1 ⟨ht.1.le, ht.2.le⟩).of_le (by simp)
  have hFsp (j : Fin 2) : ContDiff ℝ 1
      ((fun y => curvature S (B t) y k j) ∘ torusProj) := contDiff_curvature S hAsp k j
  have hwsp (j : Fin 2) : ContDiff ℝ 1 (w j t ∘ torusProj) :=
    (contDiff_torus_slice (hw j) ⟨ht.1.le, ht.2.le⟩).of_le (by simp)
  have hr (j : Fin 2) : ContDiff ℝ 1 (r j ∘ torusProj) :=
    (S.bracket.toContinuousBilinearMap.contDiff.comp (hFsp j)).clm_apply (hwsp j)
  have hg : ContDiff ℝ 1 ((fun y => (2 : ℝ) • ∑ j : Fin 2, r j y) ∘ torusProj) := by
    simpa only [Function.comp_def, Fin.sum_univ_two] using ((hr 0).add (hr 1)).const_smul (2 : ℝ)
  have hdt (y : Torus2) : HasDerivAt (fun s => w k s y)
      (covLap S.bracket (B t) (w k t) y + (2 : ℝ) • ∑ j : Fin 2, r j y) t :=
    hB.hasDerivAt_covD_curvature ht k y
  have hh := hB.hasDerivAt_covD_forcedHeat ht (u := w k) (hw k) hg hdt i x
  convert hh using 1
  have hsum : Differentiable ℝ ((fun y => ∑ j : Fin 2, r j y) ∘ torusProj) := by
    simpa only [Function.comp_def, Fin.sum_univ_two] using
      ((hr 0).add (hr 1)).differentiable (by simp)
  rw [continuation_covD_two_smul S (B t) hsum]
  have hsplit : (fun y => ∑ j : Fin 2, r j y) = fun y => r 0 y + r 1 y := by
    funext y
    exact Fin.sum_univ_two _
  rw [hsplit, continuation_covD_add S (B t) ((hr 0).differentiable (by simp))
    ((hr 1).differentiable (by simp))]
  dsimp only [r]
  rw [covD_bracket_leibniz S (B t) ((hFsp 0).differentiable (by simp))
      ((hwsp 0).differentiable (by simp)),
    covD_bracket_leibniz S (B t) ((hFsp 1).differentiable (by simp))
      ((hwsp 1).differentiable (by simp))]
  simp only [Fin.sum_univ_two, two_smul]
  dsimp only [w, f]
  abel

/-- Squared norm of the second covariant derivatives of spatial curvature. -/
@[expose] noncomputable def curvatureHessEnergy (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (x : Torus2) : ℝ :=
  ∑ p : Fin 2 × Fin 2, ‖covD S.bracket A p.1
    (covD S.bracket A p.2 (fun y => curvature S A y 0 1)) x‖ ^ 2

theorem contDiffOn_curvatureHessEnergy (S : YMHSetting n 𝔤 V) {a b : ℝ} (hab : a < b)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => curvatureHessEnergy S (B z.1) (torusProj z.2))
      (Icc a b ×ˢ univ) := by
  let f (s : ℝ) (y : Torus2) := curvature S (B s) y 0 1
  let w (j : Fin 2) (s : ℝ) := covD S.bracket (B s) j (f s)
  have hf : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2)) (Icc a b ×ˢ univ) :=
    contDiffOn_curvature S hab (by simpa using hB)
  have hw (j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => w j z.1 (torusProj z.2)) (Icc a b ×ˢ univ) :=
    contDiffOn_covD_bracket S hab (u := f) hB (by simpa using hf) j
  have hh (i j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => covD S.bracket (B z.1) i
        (w j z.1) (torusProj z.2)) (Icc a b ×ˢ univ) :=
    contDiffOn_covD_bracket S hab (u := w j) hB (by simpa using hw j) i
  simp only [curvatureHessEnergy, Fintype.sum_prod_type, Fin.sum_univ_two]
  exact (((hh 0 0).norm_sq ℝ).add ((hh 0 1).norm_sq ℝ)).add
    (((hh 1 0).norm_sq ℝ).add ((hh 1 1).norm_sq ℝ))

private theorem continuation_inner_bracket_bound (S : YMHSetting n 𝔤 V)
    (u v w : 𝔤) {M : ℝ} (hv : ‖v‖ ≤ M) :
    inner ℝ u (S.bracket v w) ≤
      ‖S.bracket.toContinuousBilinearMap‖ * M * ‖u‖ * ‖w‖ := by
  calc
    _ ≤ ‖u‖ * ‖S.bracket v w‖ := real_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖S.bracket.toContinuousBilinearMap‖ * M * ‖w‖) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (norm_bracket_le S v w).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hv (norm_nonneg _)) (norm_nonneg _))
    _ = _ := by ring

private theorem continuation_covD_curvature_component_bound (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (x : Torus2) {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ i, ‖covD S.bracket A i (fun y => curvature S A y 0 1) x‖ ≤ M)
    (i k j : Fin 2) : ‖covD S.bracket A i (fun y => curvature S A y k j) x‖ ≤ M := by
  fin_cases k <;> fin_cases j
  · simpa only [curvature_self, covD, torusPartial, deriv_const, map_zero,
      add_zero, norm_zero] using hM
  · exact hw i
  · change ‖covD S.bracket A i (fun y => curvature S A y 1 0) x‖ ≤ M
    rw [show (fun y => curvature S A y 1 0) = (fun y => -curvature S A y 0 1)
      from funext fun y => curvature_swap S A y 0 1,
      continuation_covD_neg, norm_neg]
    exact hw i
  · simpa only [curvature_self, covD, torusPartial, deriv_const, map_zero,
      add_zero, norm_zero] using hM

private theorem continuation_hess_heat_le {S : YMHSetting n 𝔤 V} {a b M₀ M₁ : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a b) B)
    {t : ℝ} (ht : t ∈ Ioo a b) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hF : ∀ x, ‖curvature S (B t) x 0 1‖ ≤ M₀)
    (hwbound : ∀ x i, ‖covD S.bracket (B t) i
      (fun y => curvature S (B t) y 0 1) x‖ ≤ M₁) (x : Torus2) :
    deriv (fun s => curvatureHessEnergy S (B s) x) t -
        (∑ j : Fin 2, torusPartial j (torusPartial j (curvatureHessEnergy S (B t))) x) ≤
      (32 * ‖S.bracket.toContinuousBilinearMap‖ * (1 + 2 * M₀)) *
        curvatureHessEnergy S (B t) x + 32 * ‖S.bracket.toContinuousBilinearMap‖ * M₁ ^ 4 := by
  let f (s : ℝ) (y : Torus2) := curvature S (B s) y 0 1
  let w (j : Fin 2) (s : ℝ) := covD S.bracket (B s) j (f s)
  let h (p : Fin 2 × Fin 2) (s : ℝ) := covD S.bracket (B s) p.1 (w p.2 s)
  let β := ‖S.bracket.toContinuousBilinearMap‖
  let Q := curvatureHessEnergy S (B t) x
  let r (p : Fin 2 × Fin 2) (j : Fin 2) :=
    S.bracket (covD S.bracket (B t) p.1 (fun y => curvature S (B t) y p.2 j) x) (w j t x) +
      S.bracket (curvature S (B t) x p.2 j) (h (p.1, j) t x) +
      S.bracket (curvature S (B t) x p.1 j) (h (j, p.2) t x)
  have hβ : 0 ≤ β := norm_nonneg _
  have hi (p : Fin 2 × Fin 2) : ‖h p t x‖ ^ 2 ≤ Q := by
    dsimp only [Q, curvatureHessEnergy]
    exact Finset.single_le_sum (f := fun p : Fin 2 × Fin 2 => ‖h p t x‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ p)
  have hQ : 0 ≤ Q := (sq_nonneg ‖h (0, 0) t x‖).trans (hi (0, 0))
  have hprod (p q : Fin 2 × Fin 2) : ‖h p t x‖ * ‖h q t x‖ ≤ Q := by
    nlinarith [hi p, hi q, sq_nonneg (‖h p t x‖ - ‖h q t x‖)]
  have hcurv (p q : Fin 2 × Fin 2) (i j : Fin 2) :
      inner ℝ (h p t x) (S.bracket (curvature S (B t) x i j) (h q t x)) ≤ β * M₀ * Q := by
    have hb := continuation_inner_bracket_bound S (h p t x) _ (h q t x)
      (continuation_curvature_component_bound S (B t) x hM₀ (hF x) i j)
    have hp := mul_le_mul_of_nonneg_left (hprod p q) (mul_nonneg hβ hM₀)
    nlinarith only [hb, hp]
  have hfirst (p : Fin 2 × Fin 2) (j : Fin 2) : inner ℝ (h p t x)
      (S.bracket (covD S.bracket (B t) p.1 (fun y => curvature S (B t) y p.2 j) x)
        (w j t x)) ≤ β * (Q + M₁ ^ 4) := by
    have hb := continuation_inner_bracket_bound S (h p t x) _ (w j t x)
      (continuation_covD_curvature_component_bound S (B t) x hM₁ (hwbound x) p.1 p.2 j)
    have hp := mul_le_mul_of_nonneg_left (hwbound x j)
      (mul_nonneg (mul_nonneg hβ hM₁) (norm_nonneg (h p t x)))
    have hy := mul_nonneg hβ (sq_nonneg (‖h p t x‖ - M₁ ^ 2))
    have hqi := mul_le_mul_of_nonneg_left (hi p) hβ
    have hz := mul_nonneg hβ (add_nonneg hQ (pow_nonneg hM₁ 4))
    nlinarith only [hb, hp, hy, hqi, hz]
  have hr (p : Fin 2 × Fin 2) (j : Fin 2) : inner ℝ (h p t x) (r p j) ≤
      β * (1 + 2 * M₀) * Q + β * M₁ ^ 4 := by
    dsimp only [r]
    rw [inner_add_right, inner_add_right]
    nlinarith only [hfirst p j, hcurv p (p.1, j) p.2 j, hcurv p (j, p.2) p.1 j]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 2 × Fin 2)))
    (fun p _ => Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 2))) (fun j _ => hr p j))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have hA : ContDiff ℝ 1 (B t ∘ torusProj) :=
    (contDiff_torus_slice hB.1 ⟨ht.1.le, ht.2.le⟩).of_le (by simp)
  have hf : ContDiff ℝ 4 (f t ∘ torusProj) :=
    contDiff_curvature S ((contDiff_torus_slice hB.1 ⟨ht.1.le, ht.2.le⟩).of_le (by simp)) 0 1
  have hw (j : Fin 2) : ContDiff ℝ 3 (w j t ∘ torusProj) :=
    contDiff_covD_bracket S ((contDiff_torus_slice hB.1 ⟨ht.1.le, ht.2.le⟩).of_le (by simp)) hf j
  have hhsp (p : Fin 2 × Fin 2) : ContDiff ℝ 2 (h p t ∘ torusProj) :=
    contDiff_covD_bracket S ((contDiff_torus_slice hB.1 ⟨ht.1.le, ht.2.le⟩).of_le (by simp))
      (hw p.2) p.1
  have hh := covariantBochner_sum_le S (A := B t) (t := t) (u := h)
    (v := fun p y => covLap S.bracket (B t) (h p t) y +
      (2 : ℝ) • ∑ j : Fin 2,
        (S.bracket (covD S.bracket (B t) p.1 (fun z => curvature S (B t) z p.2 j) y) (w j t y) +
         S.bracket (curvature S (B t) y p.2 j) (h (p.1, j) t y) +
         S.bracket (curvature S (B t) y p.1 j) (h (j, p.2) t y))) hA hhsp
    (fun p y => hB.hasDerivAt_covD_covD_curvature ht p.1 p.2 y) x
  change deriv (fun s => curvatureHessEnergy S (B s) x) t -
    (∑ j : Fin 2, torusPartial j (torusPartial j (curvatureHessEnergy S (B t))) x) ≤ _ at hh
  simp only [add_sub_cancel_left, inner_smul_right, inner_sum] at hh
  change _ ≤ 2 * ∑ p : Fin 2 × Fin 2, 2 * ∑ j : Fin 2, inner ℝ (h p t x) (r p j) at hh
  rw [← Finset.mul_sum] at hh
  dsimp only [β, Q] at hsum
  norm_num only [Nat.cast_mul, Nat.cast_ofNat] at hsum
  nlinarith only [hh, hsum]

private theorem continuation_hess_component_le (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (x : Torus2) (i k : Fin 2) :
    ‖covD S.bracket A i (covD S.bracket A k (fun y => curvature S A y 0 1)) x‖ ^ 2 ≤
      curvatureHessEnergy S A x := by
  let u (p : Fin 2 × Fin 2) :=
    covD S.bracket A p.1 (covD S.bracket A p.2 (fun y => curvature S A y 0 1)) x
  change ‖u (i, k)‖ ^ 2 ≤ ∑ p : Fin 2 × Fin 2, ‖u p‖ ^ 2
  exact Finset.single_le_sum (s := Finset.univ) (a := (i, k))
    (f := fun p => ‖u p‖ ^ 2) (fun p _ => sq_nonneg ‖u p‖) (Finset.mem_univ _)

private theorem continuation_hess_energy_smooth (S : YMHSetting n 𝔤 V)
    {A : Torus2 → OneFormVal 𝔤} (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj)) :
    ContDiff ℝ (⊤ : ℕ∞) (curvatureHessEnergy S A ∘ torusProj) := by
  have hconst : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => A (torusProj z.2)) (Icc 0 1 ×ˢ univ) :=
    hA.comp_contDiffOn contDiffOn_snd
  exact contDiff_torus_slice (f := fun _ => curvatureHessEnergy S A)
    (contDiffOn_curvatureHessEnergy S (B := fun _ => A) zero_lt_one hconst)
    (t := 0) ⟨le_rfl, zero_le_one⟩

/-- The second-covariant-derivative bound also depends only on the datum and
the chosen finite time horizon. -/
theorem exists_uniform_curvature_hessian_bound (S : YMHSetting n 𝔤 V)
    (H : ℝ) (A : Torus2 → OneFormVal 𝔤) (hH : 0 < H)
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (b : ℝ) (B : ℝ → Torus2 → OneFormVal 𝔤),
      0 < b → b ≤ H → IsYMFlowOn S (Icc 0 b) B → B 0 = A →
        ∀ t ∈ Icc 0 b, ∀ x, ∀ i k : Fin 2,
          ‖covD S.bracket (B t) i (covD S.bracket (B t) k
            (fun y => curvature S (B t) y 0 1)) x‖ ≤ M := by
  obtain ⟨M₀, hM₀, hFbound⟩ := exists_uniform_curvature_bound S A (hA.of_le (by simp))
  obtain ⟨M₁, hM₁, hwbound⟩ := exists_uniform_curvature_gradient_bound S H A hH hA
  have hqA := continuation_hess_energy_smooth S hA
  obtain ⟨N, hN⟩ := isCompact_univ.bddAbove_image
    (continuous_of_continuous_comp_torusProj hqA.continuous).continuousOn
  let E₀ := max N 0
  let c := 32 * ‖S.bracket.toContinuousBilinearMap‖ * (1 + 2 * M₀)
  let d := 32 * ‖S.bracket.toContinuousBilinearMap‖ * M₁ ^ 4
  have hE₀ : 0 ≤ E₀ := le_max_right N 0
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (by linarith)
  have hd : 0 ≤ d := mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (pow_nonneg hM₁ 4)
  let L := Real.exp (c * H) * (E₀ + d * H)
  have hL : 0 ≤ L :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg hE₀ (mul_nonneg hd hH.le))
  refine ⟨L + 1, by linarith, ?_⟩
  intro b B hb hbH hB hBA t ht x i k
  have hzero (y : Torus2) : curvatureHessEnergy S (B 0) y ≤ E₀ := by
    rw [hBA]
    exact (hN ⟨y, mem_univ y, rfl⟩).trans (le_max_left N 0)
  have hineq (s : ℝ) (hs : s ∈ Ioo 0 b) (y : Torus2) :
      deriv (fun r => curvatureHessEnergy S (B r) y) s -
          (∑ j : Fin 2, torusPartial j (torusPartial j (curvatureHessEnergy S (B s))) y) ≤
        c * curvatureHessEnergy S (B s) y + d :=
    continuation_hess_heat_le hB hs hM₀ hM₁
      (fun z => hFbound b B hb hB hBA s ⟨hs.1.le, hs.2.le⟩ z)
      (fun z j => hwbound b B hb hbH hB hBA s ⟨hs.1.le, hs.2.le⟩ z j) y
  have hh := scalarHeatComparison b c d E₀ (fun s => curvatureHessEnergy S (B s))
    hb hc hd (contDiffOn_curvatureHessEnergy S hb hB.1) hzero hineq t ht x
  have hqle : curvatureHessEnergy S (B t) x ≤ L := by
    apply hh.trans
    exact mul_le_mul
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.2.trans hbH) hc))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ht.2.trans hbH) hd))
      (add_nonneg hE₀ (mul_nonneg hd ht.1)) (Real.exp_pos _).le
  have hi := continuation_hess_component_le S (B t) x i k
  have hn := norm_nonneg (covD S.bracket (B t) i (covD S.bracket (B t) k
    (fun y => curvature S (B t) y 0 1)) x)
  nlinarith only [hi, hqle, hL, hn]

private theorem continuation_continuous_time {E : Type*} [TopologicalSpace E]
    {f : ℝ → Torus2 → E} {I : Set ℝ}
    (hf : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2))
      (I ×ˢ univ)) (x : Torus2) : ContinuousOn (fun t => f t x) I := by
  have hc : Continuous (fun z : I × Torus2 => f z.1 z.2) := by
    apply (IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
    exact hf.comp_continuous (continuous_subtype_val.prodMap continuous_id)
      (fun z => ⟨z.1.property, mem_univ _⟩)
  rw [continuousOn_iff_continuous_domRestrict]
  exact hc.comp (continuous_id.prodMk continuous_const)

private theorem continuation_norm_le_of_velocity {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f v : ℝ → E} {b C M : ℝ}
    (hf : ContinuousOn f (Icc 0 b)) (hv : ContinuousOn v (Icc 0 b))
    (hdt : ∀ s ∈ Ioo 0 b, HasDerivAt f (v s) s)
    (hbound : ∀ s ∈ Icc 0 b, ‖v s‖ ≤ C) (hzero : ‖f 0‖ ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 b) : ‖f t‖ ≤ M + C * t := by
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 b := Icc_subset_Icc le_rfl ht.2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hf.mono hsub)
    (fun s hs => hdt s ⟨hs.1, hs.2.trans_le ht.2⟩)
    ((hv.mono hsub).intervalIntegrable_of_Icc ht.1)
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := v) (a := 0) (b := t) (C := C) (fun s hs => by
      rw [Set.uIoc_of_le ht.1] at hs
      exact hbound s ⟨hs.1.le, hs.2.trans ht.2⟩)
  rw [hftc, sub_zero, abs_of_nonneg ht.1] at hn
  have hs := norm_add_le (f t - f 0) (f 0)
  rw [sub_add_cancel] at hs
  linarith

omit [FiniteDimensional ℝ 𝔤] in
private theorem continuation_partial_component {A : Torus2 → OneFormVal 𝔤}
    (hA : Differentiable ℝ (A ∘ torusProj)) (j i : Fin 2) (x : Torus2) :
    torusPartial j (fun y => A y i) x = torusPartial j A x i := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  let p := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
  have hd := p.hasFDerivAt.comp y (hA y).hasFDerivAt
  change HasFDerivAt ((fun y => A y i) ∘ torusProj) _ y at hd
  rw [torusPartial_torusProj hd.differentiableAt, torusPartial_torusProj (hA y), hd.fderiv]
  rfl

omit [FiniteDimensional ℝ 𝔤] in
private theorem continuation_oneForm_norm_le (u : OneFormVal 𝔤) :
    ‖u‖ ≤ ‖u 0‖ + ‖u 1‖ := by
  let u₀ : OneFormVal 𝔤 := PiLp.single 2 0 (u 0)
  let u₁ : OneFormVal 𝔤 := PiLp.single 2 1 (u 1)
  have heq : u = u₀ + u₁ := by
    ext i
    fin_cases i <;> simp [u₀, u₁]
  calc
    ‖u‖ = ‖u₀ + u₁‖ := congrArg norm heq
    _ ≤ _ := by simpa [u₀, u₁] using norm_add_le u₀ u₁

omit [FiniteDimensional ℝ 𝔤] in
theorem exists_smooth_initial_c1_bound {A : Torus2 → OneFormVal 𝔤}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj)) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ x, ‖A x‖ ≤ K) ∧ ∀ x j, ‖torusPartial j A x‖ ≤ K := by
  have hc := continuous_of_continuous_comp_torusProj hA.continuous
  have hp (j : Fin 2) := continuous_torusPartial (hA.of_le (by simp)) j
  obtain ⟨N, hN⟩ := isCompact_univ.bddAbove_image
    ((hc.norm.add (hp 0).norm).add (hp 1).norm).continuousOn
  refine ⟨max N 0, le_max_right N 0, ?_, ?_⟩
  · intro x
    have hh := (hN ⟨x, mem_univ x, rfl⟩).trans (le_max_left N 0)
    change ‖A x‖ + ‖torusPartial 0 A x‖ + ‖torusPartial 1 A x‖ ≤ max N 0 at hh
    linarith only [hh, norm_nonneg (torusPartial 0 A x), norm_nonneg (torusPartial 1 A x)]
  · intro x j
    have hh := (hN ⟨x, mem_univ x, rfl⟩).trans (le_max_left N 0)
    change ‖A x‖ + ‖torusPartial 0 A x‖ + ‖torusPartial 1 A x‖ ≤ max N 0 at hh
    fin_cases j
    · change ‖torusPartial (0 : Fin 2) A x‖ ≤ max N 0
      linarith [norm_nonneg (A x), norm_nonneg (torusPartial 1 A x)]
    · change ‖torusPartial (1 : Fin 2) A x‖ ≤ max N 0
      linarith [norm_nonneg (A x), norm_nonneg (torusPartial 0 A x)]

private theorem continuation_curvature_gradient_smooth {S : YMHSetting n 𝔤 V} {b : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hb : 0 < b) (hB : IsYMFlowOn S (Icc 0 b) B)
    (j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => covD S.bracket (B z.1) j
        (fun y => curvature S (B z.1) y 0 1) (torusProj z.2)) (Icc 0 b ×ˢ univ) := by
  have hf : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => curvature S (B z.1) (torusProj z.2) 0 1)
      (Icc 0 b ×ˢ univ) := contDiffOn_curvature S hb (by simpa using hB.1)
  exact contDiffOn_covD_bracket S hb (u := fun s y => curvature S (B s) y 0 1)
    hB.1 (by simpa using hf) j

private theorem continuation_velocity_smooth {S : YMHSetting n 𝔤 V} {b : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hb : 0 < b) (hB : IsYMFlowOn S (Icc 0 b) B)
    (i : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => -covDivCurvature S (B z.1) (torusProj z.2) i)
      (Icc 0 b ×ˢ univ) := by
  fin_cases i
  · change ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => -covDivCurvature S (B z.1) (torusProj z.2) 0)
      (Icc 0 b ×ˢ univ)
    simp_rw [covDivCurvature_apply_zero]
    exact (continuation_curvature_gradient_smooth hb hB 1).neg
  · change ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => -covDivCurvature S (B z.1) (torusProj z.2) 1)
      (Icc 0 b ×ˢ univ)
    simp_rw [covDivCurvature_apply_one, neg_neg]
    exact continuation_curvature_gradient_smooth hb hB 0

private theorem continuation_connection_bound {S : YMHSetting n 𝔤 V} {b K M₁ : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hb : 0 < b) (hB : IsYMFlowOn S (Icc 0 b) B)
    (hzero : ∀ x i, ‖B 0 x i‖ ≤ K)
    (hw : ∀ s ∈ Icc 0 b, ∀ x i,
      ‖covD S.bracket (B s) i (fun y => curvature S (B s) y 0 1) x‖ ≤ M₁) :
    ∀ t ∈ Icc 0 b, ∀ x i, ‖B t x i‖ ≤ K + M₁ * t := by
  intro t ht x i
  have hBi : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2) i) (Icc 0 b ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp_contDiffOn hB.1
  apply continuation_norm_le_of_velocity (continuation_continuous_time hBi.continuousOn x)
    (continuation_continuous_time (f := fun s y => -covDivCurvature S (B s) y i)
      (continuation_velocity_smooth hb hB i).continuousOn x)
    (fun s hs => ?_) (fun s hs => ?_) (hzero x i) ht
  · have hsI : s ∈ interior (Icc (0 : ℝ) b) := by simpa only [interior_Icc] using hs
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).hasFDerivAt.comp_hasDerivAt s
      (hB.2 s hsI x)
  · fin_cases i
    · change ‖-covDivCurvature S (B s) x (0 : Fin 2)‖ ≤ M₁
      rw [covDivCurvature_apply_zero, norm_neg]
      exact hw s hs x 1
    · change ‖-covDivCurvature S (B s) x (1 : Fin 2)‖ ≤ M₁
      rw [covDivCurvature_apply_one, neg_neg]
      exact hw s hs x 0

private theorem continuation_connection_partial_bound {S : YMHSetting n 𝔤 V}
    {b K C₀ M₁ M₂ : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hb : 0 < b) (hB : IsYMFlowOn S (Icc 0 b) B) (hC₀ : 0 ≤ C₀) (_hM₁ : 0 ≤ M₁)
    (hzero : ∀ x i j, ‖torusPartial j (fun y => B 0 y i) x‖ ≤ K)
    (hconn : ∀ s ∈ Icc 0 b, ∀ x i, ‖B s x i‖ ≤ C₀)
    (hw : ∀ s ∈ Icc 0 b, ∀ x i,
      ‖covD S.bracket (B s) i (fun y => curvature S (B s) y 0 1) x‖ ≤ M₁)
    (hh : ∀ s ∈ Icc 0 b, ∀ x i k, ‖covD S.bracket (B s) i
      (covD S.bracket (B s) k (fun y => curvature S (B s) y 0 1)) x‖ ≤ M₂) :
    ∀ t ∈ Icc 0 b, ∀ x i j, ‖torusPartial j (fun y => B t y i) x‖ ≤
      K + (M₂ + ‖S.bracket.toContinuousBilinearMap‖ * C₀ * M₁) * t := by
  intro t ht x i j
  let v (s : ℝ) (y : Torus2) := -covDivCurvature S (B s) y i
  have hBi : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2) i) (Icc 0 b ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp_contDiffOn hB.1
  have hv : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => v z.1 (torusProj z.2)) (Icc 0 b ×ˢ univ) :=
    continuation_velocity_smooth hb hB i
  have hpB : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => torusPartial j
        (fun y => B z.1 y i) (torusProj z.2)) (Icc 0 b ×ˢ univ) :=
    contDiffOn_torusPartial (f := fun s y => B s y i) hb (by simpa using hBi) j
  have hpv : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => torusPartial j (v z.1) (torusProj z.2))
      (Icc 0 b ×ˢ univ) := contDiffOn_torusPartial hb (by simpa using hv) j
  apply continuation_norm_le_of_velocity
    (continuation_continuous_time (f := fun s => torusPartial j (fun y => B s y i))
      hpB.continuousOn x)
    (continuation_continuous_time (f := fun s => torusPartial j (v s)) hpv.continuousOn x)
    (fun s hs => ?_) (fun s hs => ?_) (hzero x i j) ht
  · have hsI : s ∈ interior (Icc (0 : ℝ) b) := by simpa only [interior_Icc] using hs
    apply hasDerivAt_torusPartial hsI (hBi.of_le (by simp)) (fun y => ?_) x j
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).hasFDerivAt.comp_hasDerivAt s
      (hB.2 s hsI y)
  · let w (k : Fin 2) := covD S.bracket (B s) k (fun y => curvature S (B s) y 0 1)
    have hp (k : Fin 2) : ‖torusPartial j (w k) x‖ ≤
        M₂ + ‖S.bracket.toContinuousBilinearMap‖ * C₀ * M₁ := by
      have heq : torusPartial j (w k) x = covD S.bracket (B s) j (w k) x -
          S.bracket (B s x j) (w k x) := by
        rw [covD]
        abel
      rw [heq]
      apply (norm_sub_le _ _).trans
      apply add_le_add (hh s hs x j k)
      exact (norm_bracket_le S _ _).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (hconn s hs x j) (norm_nonneg _))
          (hw s hs x k) (norm_nonneg _) (mul_nonneg (norm_nonneg _) hC₀))
    fin_cases i
    · have heq : v s = fun y => -w 1 y := by
        funext y
        change -covDivCurvature S (B s) y (0 : Fin 2) =
          -covD S.bracket (B s) 1 (fun z => curvature S (B s) z 0 1) y
        rw [covDivCurvature_apply_zero]
      rw [heq]
      simpa only [torusPartial, deriv.fun_neg, norm_neg] using hp 1
    · have heq : v s = w 0 := by
        funext y
        change -covDivCurvature S (B s) y (1 : Fin 2) =
          covD S.bracket (B s) 0 (fun z => curvature S (B s) z 0 1) y
        rw [covDivCurvature_apply_one, neg_neg]
      rw [heq]
      exact hp 0

/-- Uniform connection and ordinary first-derivative bounds on every existing
smooth solution interval below a fixed finite horizon. -/
theorem smoothFlowC1Bound (S : YMHSetting n 𝔤 V) (H : ℝ)
    (A : Torus2 → OneFormVal 𝔤) (hH : 0 < H)
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (b : ℝ) (B : ℝ → Torus2 → OneFormVal 𝔤),
      0 < b → b ≤ H → IsYMFlowOn S (Icc 0 b) B → B 0 = A →
        ∀ t ∈ Icc 0 b, (∀ x, ‖B t x‖ ≤ M) ∧
          ∀ x (j : Fin 2), ‖torusPartial j (B t) x‖ ≤ M := by
  obtain ⟨K, hK, hKA, hKdA⟩ := exists_smooth_initial_c1_bound hA
  obtain ⟨M₁, hM₁, hgrad⟩ := exists_uniform_curvature_gradient_bound S H A hH hA
  obtain ⟨M₂, hM₂, hhess⟩ := exists_uniform_curvature_hessian_bound S H A hH hA
  let C₀ := K + M₁ * H
  let P := M₂ + ‖S.bracket.toContinuousBilinearMap‖ * C₀ * M₁
  let C₁ := K + P * H
  have hC₀ : 0 ≤ C₀ := add_nonneg hK (mul_nonneg hM₁ hH.le)
  have hP : 0 ≤ P := add_nonneg hM₂
    (mul_nonneg (mul_nonneg (norm_nonneg _) hC₀) hM₁)
  have hC₁ : 0 ≤ C₁ := add_nonneg hK (mul_nonneg hP hH.le)
  refine ⟨2 * (C₀ + C₁), by positivity, ?_⟩
  intro b B hb hbH hB hBA
  have hw (s : ℝ) (hs : s ∈ Icc 0 b) (x : Torus2) (i : Fin 2) :
      ‖covD S.bracket (B s) i (fun y => curvature S (B s) y 0 1) x‖ ≤ M₁ :=
    hgrad b B hb hbH hB hBA s hs x i
  have hh (s : ℝ) (hs : s ∈ Icc 0 b) (x : Torus2) (i k : Fin 2) :
      ‖covD S.bracket (B s) i (covD S.bracket (B s) k
        (fun y => curvature S (B s) y 0 1)) x‖ ≤ M₂ :=
    hhess b B hb hbH hB hBA s hs x i k
  have hzero (x : Torus2) (i : Fin 2) : ‖B 0 x i‖ ≤ K := by
    rw [hBA]
    exact (PiLp.norm_apply_le (A x) i).trans (hKA x)
  have hconn (s : ℝ) (hs : s ∈ Icc 0 b) (x : Torus2) (i : Fin 2) : ‖B s x i‖ ≤ C₀ :=
    (continuation_connection_bound hb hB hzero hw s hs x i).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hs.2.trans hbH) hM₁))
  have hdzero (x : Torus2) (i j : Fin 2) :
      ‖torusPartial j (fun y => B 0 y i) x‖ ≤ K := by
    rw [hBA, continuation_partial_component (hA.differentiable (by simp))]
    exact (PiLp.norm_apply_le (torusPartial j A x) i).trans (hKdA x j)
  have hdconn (s : ℝ) (hs : s ∈ Icc 0 b) (x : Torus2) (i j : Fin 2) :
      ‖torusPartial j (fun y => B s y i) x‖ ≤ C₁ :=
    (continuation_connection_partial_bound hb hB hC₀ hM₁ hdzero hconn hw hh s hs x i j).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hs.2.trans hbH) hP))
  intro t ht
  constructor
  · intro x
    have hn := continuation_oneForm_norm_le (B t x)
    nlinarith only [hn, hconn t ht x 0, hconn t ht x 1, hC₁]
  · intro x j
    have hBt : Differentiable ℝ (B t ∘ torusProj) :=
      (contDiff_torus_slice hB.1 ht).differentiable (by simp)
    have hi (i : Fin 2) : ‖torusPartial j (B t) x i‖ ≤ C₁ := by
      rw [← continuation_partial_component hBt j i x]
      exact hdconn t ht x i j
    have hn := continuation_oneForm_norm_le (torusPartial j (B t) x)
    nlinarith only [hn, hi 0, hi 1, hC₀]

end YangMillsGlobal

end
