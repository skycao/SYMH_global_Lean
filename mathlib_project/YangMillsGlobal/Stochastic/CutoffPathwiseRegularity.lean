/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.IsFundamentalSolOn
public import YangMillsGlobal.Stochastic.CylindricalSmoothKernel

import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.ContinuousMap.Compact
import YangMillsGlobal.Stochastic.CylindricalDyadicReconstruction
import YangMillsGlobal.Stochastic.CylindricalKernelTerminalRegulator
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel

/-!
# Positive-cutoff path integrals for weighted heat kernels

On a compact source interval, each Wiener path has a bound in a finite spatial test seminorm.
We store those spatial derivatives as continuous functions on a period cube. The bound makes
testing at the lower cutoff and integration in source time bounded linear operations on these
profiles. This proves terminal smoothness of the frozen integral on the fixed source interval.
-/

public section

open Filter MeasureTheory Set
open scoped ContinuousMap InnerProductSpace NNReal Pointwise Topology

namespace YangMillsGlobal.Proofs

section CompactFamily

open scoped ContDiff

variable {X Y : Type} {F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : Set X} {D B : Set Y} [CompactSpace B]

private noncomputable def compactFamily (f : X × Y → F)
    (hf : ContinuousOn f (S ×ˢ B)) (x : X) : C(B, F) := by
  classical
  exact if hx : x ∈ S then
    ⟨fun y => f (x, y), hf.comp_continuous (continuous_const.prodMk continuous_subtype_val)
      (fun y => ⟨hx, y.property⟩)⟩ else 0

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ F] [CompactSpace B] in
private theorem compactFamily_apply {f : X × Y → F} (hf : ContinuousOn f (S ×ˢ B))
    {x : X} (hx : x ∈ S) (y : B) : compactFamily f hf x y = f (x, y) := by
  simp [compactFamily, hx]

private noncomputable def familyDerivative : C(B, X →L[ℝ] F) →L[ℝ] X →L[ℝ] C(B, F) := by
  let eval (g : C(B, X →L[ℝ] F)) : X →ₗ[ℝ] C(B, F) :=
    { toFun := fun v => ⟨fun y => g y v, g.continuous.clm_apply continuous_const⟩
      map_add' := fun v w => ContinuousMap.ext fun y => by
        change g y (v + w) = g y v + g y w
        exact map_add _ _ _
      map_smul' := fun c v => ContinuousMap.ext fun y => by
        change g y (c • v) = c • g y v
        exact map_smul _ _ _ }
  have hbound (g : C(B, X →L[ℝ] F)) (v : X) : ‖eval g v‖ ≤ ‖g‖ * ‖v‖ :=
    (ContinuousMap.norm_le (eval g v) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
      fun y => (g y).le_of_opNorm_le (g.norm_coe_le_norm y) v
  let evalL (g : C(B, X →L[ℝ] F)) := (eval g).mkContinuous ‖g‖ (hbound g)
  let L : C(B, X →L[ℝ] F) →ₗ[ℝ] X →L[ℝ] C(B, F) :=
    { toFun := evalL
      map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => ContinuousMap.ext fun _ => rfl
      map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => ContinuousMap.ext fun _ => rfl }
  refine LinearMap.mkContinuous (E := C(B, X →L[ℝ] F)) (F := X →L[ℝ] C(B, F))
    (σ := RingHom.id ℝ) L 1 ?_
  intro g
  change ‖evalL g‖ ≤ 1 * ‖g‖
  rw [one_mul]
  exact (eval g).mkContinuous_norm_le (norm_nonneg g) (hbound g)

omit [NormedSpace ℝ Y] in
private theorem familyDerivative_apply (g : C(B, X →L[ℝ] F)) (v : X) (y : B) :
    familyDerivative g v y = g y v := rfl

omit [NormedSpace ℝ Y] in
private theorem hasFDerivWithinAt_compactFamily {f : X × Y → F} {g : X × Y → X →L[ℝ] F}
    (hS : Convex ℝ S) (hf : ContinuousOn f (S ×ˢ B)) (hg : ContinuousOn g (S ×ˢ B))
    (hd : ∀ x ∈ S, ∀ y : B, HasFDerivWithinAt (fun v => f (v, y)) (g (x, y)) S x)
    {x : X} (hx : x ∈ S) :
    HasFDerivWithinAt (compactFamily f hf) (familyDerivative (compactFamily g hg x)) S x := by
  rw [hasFDerivWithinAt_iff_isLittleO]
  refine Asymptotics.IsLittleO.of_bound fun e he => ?_
  let V : Set (X × B) := {p | ‖g (p.1, p.2) - g (x, p.2)‖ < e}
  have hV : V ∈ (𝓝[S] x) ×ˢ (⊤ : Filter B) := by
    rw [← nhdsSet_univ, isCompact_univ.prod_nhdsSet_eq_biSup]
    refine mem_iSup.2 fun y => mem_iSup.2 fun _ => ?_
    have hc₁ : ContinuousOn (fun p : X × B => g (p.1, p.2)) (S ×ˢ univ) :=
      hg.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
        (fun p hp => ⟨hp.1, p.2.property⟩)
    have hc₂ : Continuous (fun p : X × B => g (x, p.2)) :=
      hg.comp_continuous (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd))
        (fun p => ⟨hx, p.2.property⟩)
    have hcont := (hc₁.sub hc₂.continuousOn).norm (x, y) ⟨hx, mem_univ _⟩
    have h := hcont.eventually (gt_mem_nhds (show ‖g (x, ↑y) - g (x, ↑y)‖ < e by simpa))
    rwa [nhdsWithin_prod_eq, nhdsWithin_univ] at h
  obtain ⟨U, hU, hUV⟩ := mem_prod_iff_left.mp hV
  have hUV' : ∀ y : B, ∀ v ∈ U, (v, y) ∈ V := eventually_top.mp hUV
  obtain ⟨d, hdpos, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
  filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hdpos))
    self_mem_nhdsWithin] with z hz
  let L := S ∩ Metric.ball x d
  have hxL : x ∈ L := ⟨hx, Metric.mem_ball_self hdpos⟩
  have hzL : z ∈ L := ⟨hz.2, hz.1⟩
  refine (ContinuousMap.norm_le _ (mul_nonneg he.le (norm_nonneg _))).2 fun y => ?_
  change ‖compactFamily f hf z y - compactFamily f hf x y -
    familyDerivative (compactFamily g hg x) (z - x) y‖ ≤ _
  rw [compactFamily_apply hf hz.2, compactFamily_apply hf hx, familyDerivative_apply,
    compactFamily_apply hg hx]
  have hbound (v : X) (hv : v ∈ L) : ‖g (v, y) - g (x, y)‖ ≤ e :=
    (hUV' y v (hball ⟨hv.2, hv.1⟩)).le
  have h := (hS.inter (convex_ball x d)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun v => f (v, y) - g (x, y) (v - x))
    (s := L) (fun v hv => ((hd v hv.1 y).sub
      (((g (x, y)).hasFDerivAt.comp v ((hasFDerivAt_id v).sub_const x)).hasFDerivWithinAt)).mono
        inter_subset_left)
    hbound hxL hzL
  simpa [sub_right_comm] using h

private theorem contDiffOn_compactFamily_nat (hS : Convex ℝ S) (hU : UniqueDiffOn ℝ S)
    (hD : UniqueDiffOn ℝ D) (hBD : B ⊆ D) (n : ℕ) :
    ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X × Y → F}
      (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (S ×ˢ D)),
      ContDiffOn ℝ (n : ℕ∞ω) (compactFamily f (hf.continuousOn.mono
        (fun _ hp => ⟨hp.1, hBD hp.2⟩))) S := by
  induction n with
  | zero =>
    intro F _ _ f hf
    have hG : ContinuousOn (fun p : S × B => f (p.1, p.2)) univ :=
      hf.continuousOn.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)).continuousOn
        (fun p _ => ⟨p.1.property, hBD p.2.property⟩)
    rw [Nat.cast_zero, contDiffOn_zero, continuousOn_iff_continuous_domRestrict]
    let G : C(S × B, F) := ⟨_, continuousOn_univ.mp hG⟩
    have hcurr : Continuous G.curry := (G.curry).continuous
    exact hcurr.congr fun p => ContinuousMap.ext fun y =>
      (compactFamily_apply _ p.property y).symm
  | succ n ih =>
    intro F _ _ f hf
    let L := ContinuousLinearMap.inl ℝ X Y
    let g (p : X × Y) : X →L[ℝ] F := (fderivWithin ℝ f (S ×ˢ D) p).comp L
    have hg : ContDiffOn ℝ (⊤ : ℕ∞) g (S ×ˢ D) :=
      ((ContinuousLinearMap.compL ℝ X (X × Y) F).flip L).contDiff.comp_contDiffOn
        (hf.fderivWithin (hU.prod hD) (by simp))
    have hDer (x : X) (hx : x ∈ S) := hasFDerivWithinAt_compactFamily hS
      (hf.continuousOn.mono (fun _ hp => ⟨hp.1, hBD hp.2⟩))
      (hg.continuousOn.mono (fun _ hp => ⟨hp.1, hBD hp.2⟩)) (g := g)
      (fun x hx y => by
        have hxy : (x, (y : Y)) ∈ S ×ˢ D := ⟨hx, hBD y.property⟩
        have hm : MapsTo (fun v : X => (v, (y : Y))) S (S ×ˢ D) :=
          fun _ hu => ⟨hu, hBD y.property⟩
        have hin : HasFDerivWithinAt (fun v : X => (v, (y : Y))) L S x :=
          ((hasFDerivAt_id x).prodMk (hasFDerivAt_const (y : Y) x)).hasFDerivWithinAt
        exact ((hf.differentiableOn (by simp) (x, y) hxy).hasFDerivWithinAt).comp x hin hm) hx
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin hU]
    refine ⟨fun x hx => (hDer x hx).differentiableWithinAt, by simp, ?_⟩
    have hSmooth := (familyDerivative (B := B) (X := X) (F := F)).contDiff.comp_contDiffOn (ih hg)
    refine hSmooth.congr fun x hx => ?_
    exact (hDer x hx).fderivWithin (hU x hx)

private theorem contDiffOn_compactFamily (hS : Convex ℝ S) (hU : UniqueDiffOn ℝ S)
    (hD : UniqueDiffOn ℝ D) (hBD : B ⊆ D) {f : X × Y → F}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (S ×ˢ D)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (compactFamily f (hf.continuousOn.mono
      (fun _ hp => ⟨hp.1, hBD hp.2⟩))) S :=
  contDiffOn_infty.mpr fun n => contDiffOn_compactFamily_nat hS hU hD hBD n hf

end CompactFamily

private abbrev Cover := Fin 2 → ℝ
private abbrev Terminal := ℝ × Cover

section TestJets

private noncomputable def periodCube : Set Cover := Icc 0 (fun _ => 2 * Real.pi)

private local instance compactPeriodCube : CompactSpace periodCube :=
  isCompact_iff_compactSpace.mp isCompact_Icc

private local instance compactTimeInterval (r t : ℝ) : CompactSpace (Icc r t) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

private local instance continuousAddJetCoordinates (k : ℕ) :
    ∀ j : Fin (k + 1), ContinuousAdd (Cover [×j.val]→L[ℝ] ℝ) := fun _ => inferInstance

private theorem exists_cube_lift (x : Torus2) : ∃ y : periodCube, torusProj y = x := by
  have h (i : Fin 2) : ∃ t ∈ Icc (0 : ℝ) (2 * Real.pi), (t : AddCircle (2 * Real.pi)) = x i := by
    have hi : x i ∈ ((↑) : ℝ → AddCircle (2 * Real.pi)) '' Icc 0 (0 + 2 * Real.pi) := by
      rw [AddCircle.coe_image_Icc_eq]
      exact mem_univ _
    simpa only [zero_add, mem_image] using hi
  choose y hy hy' using h
  exact ⟨⟨y, fun i => (hy i).1, fun i => (hy i).2⟩, funext hy'⟩

private theorem contDiffOn_spatialTestJet {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {S : Set H} (hS : UniqueDiffOn ℝ S) {f : H → Torus2 → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : H × Cover => f p.1 (torusProj p.2)) (S ×ˢ univ))
    (j : ℕ) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : H × Cover => iteratedFDeriv ℝ j (f p.1 ∘ torusProj) p.2) (S ×ˢ univ) := by
  let A := S ×ˢ (univ : Set Cover)
  let F (p : H × Cover) := f p.1 (torusProj p.2)
  let L := ContinuousLinearMap.inr ℝ H Cover
  let R := ContinuousMultilinearMap.compContinuousLinearMapL (ι := Fin j) (F := ℝ) (fun _ => L)
  have hA : UniqueDiffOn ℝ A := hS.prod uniqueDiffOn_univ
  have hj (j : ℕ) : ContDiffOn ℝ (⊤ : ℕ∞) (iteratedFDerivWithin ℝ j F A) A := by
    induction j with
    | zero =>
      rw [iteratedFDerivWithin_zero_eq_comp]
      exact (continuousMultilinearCurryFin0 ℝ (H × Cover) ℝ).symm.toContinuousLinearEquiv
        |>.contDiff.comp_contDiffOn hf
    | succ j ih =>
      rw [iteratedFDerivWithin_succ_eq_comp_left]
      have hh : ContDiffOn ℝ (⊤ : ℕ∞) (fderivWithin ℝ (iteratedFDerivWithin ℝ j F A) A) A :=
        ih.fderivWithin hA (by simp)
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => H × Cover) ℝ).symm
        |>.toContinuousLinearEquiv.contDiff.comp_contDiffOn hh
  refine (R.contDiff.comp_contDiffOn (hj j)).congr fun p hp => ?_
  let a : H × Cover := (p.1, 0)
  let G (u : H × Cover) := F (u + a)
  let U := (fun u : H × Cover => u + a) ⁻¹' A
  have hUeq : U = (fun u : H × Cover => u + -a) '' A := by
    ext z
    constructor
    · intro hz
      exact ⟨z + a, hz, add_neg_cancel_right z a⟩
    · rintro ⟨y, hy, rfl⟩
      change y + -a + a ∈ A
      simpa only [neg_add_cancel_right] using hy
  have hU : UniqueDiffOn ℝ U := by
    rw [hUeq]
    exact hA.image (f' := fun _ => ContinuousLinearMap.id ℝ _)
      (fun z _ => ((hasFDerivAt_id z).add_const (-a)).hasFDerivWithinAt)
      (fun _ _ => denseRange_id)
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) G U :=
    hf.comp (contDiff_id.add contDiff_const).contDiffOn fun _ hz => hz
  have hp₁ : p.1 ∈ S := hp.1
  have hpre : L ⁻¹' U = univ := by ext z; simp [U, A, L, a, hp₁]
  have hx : L p.2 ∈ U := by change p.2 ∈ L ⁻¹' U; rw [hpre]; exact mem_univ _
  have hpreU : UniqueDiffOn ℝ (L ⁻¹' U) := by rw [hpre]; exact uniqueDiffOn_univ
  have h := L.iteratedFDerivWithin_comp_right hG hU hpreU hx (i := j) (by simp)
  rw [hpre, iteratedFDerivWithin_univ] at h
  change iteratedFDeriv ℝ j (G ∘ L) p.2 =
    (iteratedFDerivWithin ℝ j G U (L p.2)).compContinuousLinearMap (fun _ => L) at h
  have hGL : G ∘ L = f p.1 ∘ torusProj := by funext z; simp [G, F, L, a]
  have hadd : L p.2 + a = p := by simp [L, a]
  have hUtrans : a +ᵥ U = A := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      change y + a ∈ A at hy
      simpa only [vadd_eq_add, add_comm] using hy
    · intro hz
      refine ⟨z - a, ?_, by simp [vadd_eq_add]⟩
      change z - a + a ∈ A
      simpa only [sub_add_cancel] using hz
  have hh : iteratedFDerivWithin ℝ j G U (L p.2) = iteratedFDerivWithin ℝ j F A p := by
    change iteratedFDerivWithin ℝ j (fun u => F (u + a)) U (L p.2) = _
    rw [iteratedFDerivWithin_comp_add_right, hUtrans, hadd]
  rw [hGL, hh] at h
  exact h

private noncomputable def testJet (k : ℕ) :
    testFunctions →ₗ[ℝ] ∀ j : Fin (k + 1), C(periodCube, Cover [×j.val]→L[ℝ] ℝ) where
  toFun φ j := by
    have hφ : ContDiff ℝ (⊤ : ℕ∞) ((φ : Torus2 → ℝ) ∘ torusProj) := φ.property
    exact ⟨fun y => iteratedFDeriv ℝ j.val ((φ : Torus2 → ℝ) ∘ torusProj) y,
      (hφ.continuous_iteratedFDeriv (by simp)).comp continuous_subtype_val⟩
  map_add' φ ψ := by
    funext j
    apply ContinuousMap.ext
    intro y
    have hφ : ContDiff ℝ (⊤ : ℕ∞) ((φ : Torus2 → ℝ) ∘ torusProj) := φ.property
    have hψ : ContDiff ℝ (⊤ : ℕ∞) ((ψ : Torus2 → ℝ) ∘ torusProj) := ψ.property
    exact congrFun (iteratedFDeriv_add (hφ.of_le (by simp)) (hψ.of_le (by simp))) (y : Cover)
  map_smul' c φ := by
    funext j
    apply ContinuousMap.ext
    intro y
    have hφ : ContDiffAt ℝ j.val ((φ : Torus2 → ℝ) ∘ torusProj) (y : Cover) :=
      (show ContDiff ℝ (⊤ : ℕ∞) ((φ : Torus2 → ℝ) ∘ torusProj) from φ.property)
        |>.contDiffAt.of_le (by simp)
    change iteratedFDeriv ℝ j.val (c • ((φ : Torus2 → ℝ) ∘ torusProj)) (y : Cover) = _
    exact iteratedFDeriv_const_smul_apply hφ

private theorem testJet_injective (k : ℕ) : Function.Injective (testJet k) := by
  intro φ ψ h
  apply Subtype.ext
  funext x
  obtain ⟨y, hy⟩ := exists_cube_lift x
  have hh := congrArg (fun F => F (0 : Fin (k + 1)) y (fun i => Fin.elim0 i)) h
  change iteratedFDeriv ℝ 0 ((φ : Torus2 → ℝ) ∘ torusProj) (y : Cover) Fin.elim0 =
    iteratedFDeriv ℝ 0 ((ψ : Torus2 → ℝ) ∘ torusProj) (y : Cover) Fin.elim0 at hh
  simpa only [iteratedFDeriv_zero_apply, Function.comp_apply, hy] using hh

private theorem cNorm_le_testJet_norm (k : ℕ) (φ : testFunctions) :
    cNorm k φ ≤ (k + 1) * ‖testJet k φ‖ := by
  unfold cNorm
  calc
    _ ≤ ∑ _j ∈ Finset.range (k + 1), ‖testJet k φ‖ := by
      apply Finset.sum_le_sum
      intro j hj
      let i : Fin (k + 1) := ⟨j, Finset.mem_range.mp hj⟩
      apply ciSup_le
      intro z
      obtain ⟨y, hy⟩ := exists_cube_lift (torusProj z)
      have ht (v : Cover) : torusProj (v + ((y : Cover) - z)) = torusProj v := by
        funext l
        have hl : ((y : Cover) l : AddCircle (2 * Real.pi)) =
            (z l : AddCircle (2 * Real.pi)) := congrFun hy l
        simp [torusProj, hl]
      have he : (fun v => ((φ : Torus2 → ℝ) ∘ torusProj) (v + ((y : Cover) - z))) =
          (φ : Torus2 → ℝ) ∘ torusProj := by
        funext v
        simp only [Function.comp_apply, ht]
      have hder := iteratedFDeriv_comp_add_right (𝕜 := ℝ)
        (f := (φ : Torus2 → ℝ) ∘ torusProj) j ((y : Cover) - z) z
      rw [he, show z + ((y : Cover) - z) = y by abel] at hder
      rw [hder]
      exact ((testJet k φ i).norm_coe_le_norm y).trans (norm_le_pi_norm (testJet k φ) i)
    _ = _ := by simp [nsmul_eq_mul]

private abbrev TestJets (k : ℕ) := ∀ j : Fin (k + 1), C(periodCube, Cover [×j.val]→L[ℝ] ℝ)

private noncomputable local instance normedAddCommGroupTestJets (k : ℕ) :
    NormedAddCommGroup (TestJets k) :=
  Pi.normedAddCommGroup

private noncomputable local instance normedSpaceTestJets (k : ℕ) : NormedSpace ℝ (TestJets k) :=
  Pi.normedSpace

private noncomputable def smoothTest (f : Torus2 → ℝ) : testFunctions :=
  open Classical in if hf : f ∈ testFunctions then ⟨f, hf⟩ else 0

private theorem smoothTest_coe {f : Torus2 → ℝ} (hf : f ∈ testFunctions) :
    (smoothTest f : Torus2 → ℝ) = f := by simp [smoothTest, hf]

private theorem exists_smooth_testJetFamily {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} (hs : Convex ℝ S) (hS : UniqueDiffOn ℝ S) {r t : ℝ} (hr : 0 < r)
    {f : X × ℝ → Torus2 → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : (X × ℝ) × Cover => f p.1 (torusProj p.2))
      ((S ×ˢ Ioi 0) ×ˢ univ)) (k : ℕ) :
    ∃ H : X → C(Icc r t, TestJets k), ContDiffOn ℝ (⊤ : ℕ∞) H S ∧
      ∀ x ∈ S, ∀ s : Icc r t, H x s = testJet k (smoothTest (f (x, s))) := by
  let D := S ×ˢ Ioi (0 : ℝ)
  have hD : UniqueDiffOn ℝ D := hS.prod isOpen_Ioi.uniqueDiffOn
  let F (j : Fin (k + 1)) (p : (X × ℝ) × Cover) :=
    iteratedFDeriv ℝ j.val (f p.1 ∘ torusProj) p.2
  have hF (j : Fin (k + 1)) : ContDiffOn ℝ (⊤ : ℕ∞) (F j) (D ×ˢ univ) :=
    contDiffOn_spatialTestJet hD hf j.val
  let J (p : X × ℝ) : TestJets k := fun j => compactFamily (F j)
    ((hF j).continuousOn.mono (fun _ hp => ⟨hp.1, mem_univ _⟩)) p
  have hJ : ContDiffOn ℝ (⊤ : ℕ∞) J (S ×ˢ Ioi 0) := by
    apply contDiffOn_pi.mpr
    intro j
    exact contDiffOn_compactFamily (hs.prod (convex_Ioi _)) hD uniqueDiffOn_univ
      (subset_univ _) (hF j)
  refine ⟨compactFamily J (hJ.continuousOn.mono (fun _ hp => ⟨hp.1, hr.trans_le hp.2.1⟩)),
    contDiffOn_compactFamily (B := Icc r t) hs hS isOpen_Ioi.uniqueDiffOn
      (fun _ h => hr.trans_le h.1) hJ, ?_⟩
  intro x hx s
  rw [compactFamily_apply _ hx]
  have hp : (x, (s : ℝ)) ∈ D := ⟨hx, hr.trans_le s.property.1⟩
  have htest : f (x, s) ∈ testFunctions := by
    change ContDiff ℝ (⊤ : ℕ∞) (f (x, s) ∘ torusProj)
    rw [← contDiffOn_univ]
    exact hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨hp, mem_univ _⟩)
  funext j
  apply ContinuousMap.ext
  intro y
  change compactFamily (F j) _ (x, ↑s) y =
    iteratedFDeriv ℝ j.val ((smoothTest (f (x, s)) : Torus2 → ℝ) ∘ torusProj) y
  rw [compactFamily_apply _ hp, smoothTest_coe htest]

private theorem exists_testJet_evaluation (k : ℕ) (ℓ : testFunctions →ₗ[ℝ] ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hℓ : ∀ φ : testFunctions, ‖ℓ φ‖ ≤ M * cNorm k φ) :
    ∃ L : TestJets k →L[ℝ] ℝ, ‖L‖ ≤ M * (k + 1) ∧
      ∀ φ, L (testJet k φ) = ℓ φ := by
  let e := LinearEquiv.ofInjective (testJet k) (testJet_injective k)
  let J := ℓ.comp e.symm.toLinearMap
  let C := M * (k + 1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbound (u : LinearMap.range (testJet k)) : ‖J u‖ ≤ C * ‖u‖ := by
    obtain ⟨φ, rfl⟩ := e.surjective u
    change ‖ℓ (e.symm (e φ))‖ ≤ C * ‖(e φ : TestJets k)‖
    rw [e.symm_apply_apply, show (e φ : TestJets k) = testJet k φ from rfl]
    exact (hℓ φ).trans (by
      dsimp only [C]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (cNorm_le_testJet_norm k φ) hM)
  let Jc := J.mkContinuous C hbound
  obtain ⟨L, hL, hn⟩ := exists_extension_norm_eq (LinearMap.range (testJet k)) Jc
  refine ⟨L, hn.trans_le (J.mkContinuous_norm_le hC hbound), fun φ => ?_⟩
  calc
    L (testJet k φ) = Jc (e φ) := hL (e φ)
    _ = ℓ φ := by change ℓ (e.symm (e φ)) = ℓ φ; rw [e.symm_apply_apply]

private theorem exists_integral_evaluation {B V : Type*} [TopologicalSpace B] [CompactSpace B]
    [MeasurableSpace B] [OpensMeasurableSpace B] {μ : Measure B} [IsFiniteMeasure μ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (L : B → V →L[ℝ] ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hL : ∀ s, ‖L s‖ ≤ M) :
    ∃ J : C(B, V) →L[ℝ] ℝ, ∀ H : C(B, V), Continuous (fun s => L s (H s)) →
      J H = ∫ s, L s (H s) ∂μ := by
  let eval (H : C(B, V)) (s : B) := L s (H s)
  let D : Submodule ℝ C(B, V) :=
    { carrier := {H | Continuous (eval H)}
      zero_mem' := by
        change Continuous (fun s => L s 0)
        simpa only [map_zero] using (continuous_const : Continuous (fun _ : B => (0 : ℝ)))
      add_mem' := by
        intro H J hH hJ
        change Continuous (eval (H + J))
        exact ((show Continuous (eval H) from hH).add
          (show Continuous (eval J) from hJ)).congr fun s => by simp [eval]
      smul_mem' := by
        intro c H hH
        change Continuous (eval (c • H))
        exact ((show Continuous (eval H) from hH).const_smul c).congr
          fun s => by simp [eval] }
  have hcont (H : D) : Continuous (eval H) := H.property
  let J : D →ₗ[ℝ] ℝ :=
    { toFun := fun H => ∫ s, eval H s ∂μ
      map_add' := fun H J => by
        simpa only [eval, Submodule.coe_add, ContinuousMap.add_apply, map_add] using
          integral_add ((hcont H).integrable_of_hasCompactSupport (.of_compactSpace _))
            ((hcont J).integrable_of_hasCompactSupport (.of_compactSpace _))
      map_smul' := fun c H => by
        simp only [eval, Submodule.coe_smul, ContinuousMap.smul_apply, map_smul, RingHom.id_apply]
        exact integral_smul c _ }
  have hbound (H : D) : ‖J H‖ ≤ (M * (μ univ).toReal) * ‖H‖ := by
    change ‖∫ s, eval H s ∂μ‖ ≤ _
    calc
      _ ≤ (M * ‖(H : C(B, V))‖) * (μ univ).toReal := by
        apply norm_integral_le_of_norm_le_const
        exact ae_of_all _ fun s => ((L s).le_of_opNorm_le (hL s) ((H : C(B, V)) s)).trans
          (mul_le_mul_of_nonneg_left ((H : C(B, V)).norm_coe_le_norm s) hM)
      _ = _ := by rw [mul_right_comm]; rfl
  obtain ⟨J', hJ', _⟩ := exists_extension_norm_eq D (J.mkContinuous _ hbound)
  exact ⟨J', fun H hH => hJ' ⟨H, hH⟩⟩

private theorem contDiffOn_tested_path_inputs {X : Type} {E Ω : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E} (hW : IsCylindricalWiener 𝓕 P W)
    (ω : Ω) (v : E) {S : Set X} (hS : Convex ℝ S) (hU : UniqueDiffOn ℝ S)
    {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) {f : X × ℝ → Torus2 → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : (X × ℝ) × Cover => f p.1 (torusProj p.2))
      ((S ×ˢ Ioi 0) ×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => inner ℝ (W ω r (smoothTest (f (x, r)))) v) S ∧
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => ∫ s in r..t, inner ℝ (W ω s (smoothTest (f (x, s)))) v) S ∧
    ∀ x ∈ S, ContinuousOn (fun s => inner ℝ (W ω s (smoothTest (f (x, s)))) v) (Icc r t) := by
  let t₀ : ℝ≥0 := ⟨t, hr.le.trans hrt⟩
  obtain ⟨k, C, hC⟩ := hW.isDistribution ω t₀
  let M := max C 0 * ‖v‖
  have hM : 0 ≤ M := mul_nonneg (le_max_right _ _) (norm_nonneg _)
  let J (s : ℝ) : testFunctions →ₗ[ℝ] ℝ := (innerSL ℝ v).toLinearMap.comp (W ω s)
  have hJ (s : Icc r t) (φ : testFunctions) : ‖J s φ‖ ≤ M * cNorm k φ := by
    have hs : 0 ≤ (s : ℝ) := hr.le.trans s.property.1
    have hst : (s : ℝ).toNNReal ≤ t₀ := by
      exact_mod_cast (show ((s : ℝ).toNNReal : ℝ) ≤ (t₀ : ℝ) by
        rw [Real.coe_toNNReal _ hs]; exact s.property.2)
    have hdist := hC (s : ℝ).toNNReal hst φ
    rw [Real.coe_toNNReal _ hs] at hdist
    have hcn : 0 ≤ cNorm k φ :=
      Finset.sum_nonneg fun _ _ => Real.iSup_nonneg fun _ => norm_nonneg _
    have hdist' := hdist.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hcn)
    calc
      _ = ‖inner ℝ v (W ω s φ)‖ := rfl
      _ ≤ ‖v‖ * ‖W ω s φ‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (max C 0 * cNorm k φ) := mul_le_mul_of_nonneg_left hdist' (norm_nonneg _)
      _ = _ := by dsimp [M]; ring
  have hExist (s : Icc r t) := exists_testJet_evaluation k (J s) hM (hJ s)
  choose L hL hEq using hExist
  obtain ⟨H, hH, hHJet⟩ := exists_smooth_testJetFamily hS hU hr hf k (t := t)
  have hconst (φ : testFunctions) : Continuous (fun s : Icc r t => J s φ) := by
    refine ((innerSL ℝ v).continuous.comp ((hW.continuous ω φ).comp
      (continuous_real_toNNReal.comp continuous_subtype_val))).congr fun s => ?_
    change inner ℝ v (W ω (s : ℝ).toNNReal φ) = inner ℝ v (W ω s φ)
    rw [Real.coe_toNNReal _ (hr.le.trans s.property.1)]
  have hEval (x : X) (hx : x ∈ S) : Continuous (fun s : Icc r t => L s (H x s)) := by
    rw [continuous_iff_continuousAt]
    intro u
    have hsmall : Tendsto (fun s : Icc r t => L s (H x s - H x u)) (𝓝 u) (𝓝 (0 : ℝ)) := by
      apply squeeze_zero_norm' (a := fun s => (M * (k + 1)) * ‖H x s - H x u‖)
      · exact Eventually.of_forall fun s => (L s).le_of_opNorm_le (hL s) _
      · have hsub : Continuous (fun s : Icc r t => H x s - H x u) :=
          (H x).continuous.sub continuous_const
        simpa only [sub_self, norm_zero, mul_zero] using
          (hsub.norm.continuousAt (x := u)).tendsto.const_mul (M * (k + 1))
    have hc : Continuous (fun s : Icc r t => L s (H x u)) := by
      simpa only [hHJet x hx u, hEq] using hconst (smoothTest (f (x, u)))
    change Tendsto (fun s : Icc r t => L s (H x s)) (𝓝 u) (𝓝 (L u (H x u)))
    simpa only [Pi.add_apply, map_sub, sub_add_cancel, zero_add] using
      hsmall.add (hc.continuousAt (x := u))
  let μ := (volume : Measure ℝ).comap ((↑) : Icc r t → ℝ)
  let finiteμ : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [show μ = (volume : Measure ℝ).comap ((↑) : Icc r t → ℝ) from rfl,
      (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply, Set.image_univ,
      Subtype.range_coe]
    exact isCompact_Icc.measure_lt_top
  obtain ⟨I, hI⟩ := exists_integral_evaluation (μ := μ) L
    (mul_nonneg hM (by positivity)) hL
  let r₀ : Icc r t := ⟨r, ⟨le_rfl, hrt⟩⟩
  let ev : C(Icc r t, TestJets k) →L[ℝ] TestJets k := ContinuousMap.evalCLM ℝ r₀
  have hEvalCLM : ContDiff ℝ (⊤ : ℕ∞) (fun x : C(Icc r t, TestJets k) => L r₀ (x r₀)) := by
    exact (L r₀).contDiff.comp ev.contDiff
  constructor
  · refine (hEvalCLM.comp_contDiffOn hH).congr fun x hx => ?_
    change inner ℝ (W ω r (smoothTest (f (x, r)))) v = L r₀ (H x r₀)
    rw [hHJet x hx r₀, hEq]
    exact real_inner_comm _ _
  have he (x : X) (hx : x ∈ S) (s : Icc r t) :
      L s (H x s) = inner ℝ (W ω s (smoothTest (f (x, s)))) v := by
    rw [hHJet x hx s, hEq]
    exact real_inner_comm _ _
  refine ⟨(I.contDiff.comp_contDiffOn hH).congr (fun x hx => ?_), fun x hx => ?_⟩
  · change (∫ s in r..t, inner ℝ (W ω s (smoothTest (f (x, s)))) v) = I (H x)
    rw [hI (H x) (hEval x hx)]
    simp_rw [he x hx]
    rw [intervalIntegral.integral_of_le hrt, ← integral_Icc_eq_integral_Ioc]
    exact (integral_subtype_comap measurableSet_Icc
      (fun s => inner ℝ (W ω s (smoothTest (f (x, s)))) v)).symm
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (hEval x hx).congr (he x hx)

end TestJets

private local instance compactLiftedPeriodCube :
    CompactSpace (Icc (0 : Cover) (fun _ => 2 * Real.pi)) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {T : ℝ}

private theorem contDiffOn_pairKernel_fixed_interval {X : Type} {Ω : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E} (hW : IsCylindricalWiener 𝓕 P W)
    (ω : Ω) {S : Set X} (hS : Convex ℝ S) (hU : UniqueDiffOn ℝ S)
    {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) {F : X × ℝ → Torus2 → E →L[ℝ] E}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : (X × ℝ) × Cover => F p.1 (torusProj p.2))
      ((S ×ˢ Ioi 0) ×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => pairKernel (W ω r) (F (z, r))) S ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => ∫ s in r..t, pairKernel (W ω s) (F (z, s))) S := by
  let e := stdOrthonormalBasis ℝ E
  let f (i j : Fin (Module.finrank ℝ E)) (p : X × ℝ) (y : Torus2) :=
    inner ℝ (e j) (F p y (e i))
  let g (i j : Fin (Module.finrank ℝ E)) (z : X) (s : ℝ) :=
    inner ℝ (W ω s (smoothTest (f i j (z, s)))) (e i)
  have hf (i j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (X × ℝ) × Cover => f i j p.1 (torusProj p.2)) ((S ×ˢ Ioi 0) ×ˢ univ) :=
    (innerSL ℝ (e j)).contDiff.comp_contDiffOn
      ((ContinuousLinearMap.apply ℝ E (e i)).contDiff.comp_contDiffOn hF)
  have hg (i j : Fin (Module.finrank ℝ E)) :=
    contDiffOn_tested_path_inputs hW ω (e i) hS hU hr hrt (hf i j)
  have heq (z : X) (hz : z ∈ S) (s : ℝ) (hs : 0 < s) :
      pairKernel (W ω s) (F (z, s)) = ∑ i, ∑ j, g i j z s • e j := by
    have hmem : (z, s) ∈ S ×ˢ Ioi (0 : ℝ) := ⟨hz, hs⟩
    have hFs : ContDiff ℝ (⊤ : ℕ∞) (F (z, s) ∘ torusProj) := by
      rw [← contDiffOn_univ]
      exact hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun _ _ => ⟨hmem, mem_univ _⟩)
    rw [pairKernel_eq_sum_matrixTests _ _ hFs]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have htest : f i j (z, s) ∈ testFunctions := by
      change ContDiff ℝ (⊤ : ℕ∞) (f i j (z, s) ∘ torusProj)
      rw [← contDiffOn_univ]
      exact (hf i j).comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun _ _ => ⟨hmem, mem_univ _⟩)
    have hφ : smoothTest (f i j (z, s)) = pairKernelMatrixTest (F (z, s)) hFs i j :=
      Subtype.ext (smoothTest_coe htest)
    simp only [g, hφ, e]
  constructor
  · refine (ContDiffOn.sum (s := Finset.univ) fun i _ =>
      ContDiffOn.sum (s := Finset.univ) fun j _ =>
        (hg i j).1.smul (contDiffOn_const (c := e j))).congr ?_
    exact fun z hz => heq z hz r hr
  · refine (ContDiffOn.sum (s := Finset.univ) fun i _ =>
      ContDiffOn.sum (s := Finset.univ) fun j _ =>
        (hg i j).2.1.smul (contDiffOn_const (c := e j))).congr ?_
    intro z hz
    have hgi (i j : Fin (Module.finrank ℝ E)) :
        IntervalIntegrable (fun s => g i j z s • e j) volume r t :=
      (((hg i j).2.2 z hz).smul continuousOn_const).intervalIntegrable_of_Icc hrt
    have ht : (∫ s in r..t, pairKernel (W ω s) (F (z, s))) =
        ∫ s in r..t, ∑ i, ∑ j, g i j z s • e j := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hrt] at hs
      exact heq z hz s (hr.trans_le hs.1)
    rw [ht, intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro j _
        exact intervalIntegral.integral_smul_const _ _
      · exact fun j _ => hgi i j
    · intro i _
      rw [show (fun s => ∑ j, g i j z s • e j) = ∑ j, (fun s => g i j z s • e j) by
        funext s; rw [Finset.sum_apply]]
      exact IntervalIntegrable.sum Finset.univ fun j _ => hgi i j

/-- Internal. The lag-weighted kernel, extended by zero beyond its terminal time. -/
@[expose] noncomputable def zeroExtendedLagKernel
    (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) (a : ℝ → ℝ)
    (t : ℝ) (x : Torus2) (s : ℝ) (y : Torus2) : E →L[ℝ] E :=
  if s < t then a (t - s) • K s y t x else 0

omit [FiniteDimensional ℝ E] in
private theorem zeroExtendedLagKernel_eq_zero_of_lag_lt
    {K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} {a : ℝ → ℝ}
    {δ : ℝ} (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0) {s t : ℝ} (h : t - s < δ)
    (x y : Torus2) : zeroExtendedLagKernel K a t x s y = 0 := by
  by_cases hst : s < t
  · simp [zeroExtendedLagKernel, hst, ha₀ _ ⟨sub_nonneg.2 hst.le, h.le⟩]
  · simp [zeroExtendedLagKernel, hst]

/-- Internal. The zero strip gives joint smoothness at positive source times, including
at the moving diagonal and the closed terminal horizon. -/
theorem contDiffOn_zeroExtendedLagKernel
    {A : ℝ → (Torus2 → E) → Torus2 → E} {K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hK : IsFundamentalSolOn A T K) {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × (ℝ × (Fin 2 → ℝ))) × (Fin 2 → ℝ) =>
        zeroExtendedLagKernel K a p.1.2.1 (torusProj p.1.2.2) p.1.1 (torusProj p.2))
      ((Ioi (0 : ℝ) ×ˢ (Iic T ×ˢ (univ : Set (Fin 2 → ℝ)))) ×ˢ univ) := by
  let D : Set ((ℝ × Terminal) × Cover) := (Ioi 0 ×ˢ (Iic T ×ˢ univ)) ×ˢ univ
  let B : Set ((ℝ × Terminal) × Cover) := {p | p.1.1 < p.1.2.1}
  let C : Set ((ℝ × Terminal) × Cover) := {p | p.1.2.1 - p.1.1 < δ}
  let F (p : (ℝ × Terminal) × Cover) :=
    zeroExtendedLagKernel K a p.1.2.1 (torusProj p.1.2.2) p.1.1 (torusProj p.2)
  let G (p : (ℝ × Terminal) × Cover) : ℝ × Cover × ℝ × Cover :=
    (p.1.1, p.2, p.1.2.1, p.1.2.2)
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := by fun_prop
  have hB : IsOpen B := isOpen_lt continuous_fst.fst continuous_fst.snd.fst
  have hC : IsOpen C :=
    isOpen_lt (continuous_fst.snd.fst.sub continuous_fst.fst) continuous_const
  have hlag : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × Terminal) × Cover => p.1.2.1 - p.1.1) := by
    fun_prop
  have hFD : ContDiffOn ℝ (⊤ : ℕ∞) F (D ∩ B) := by
    refine ((ha.comp hlag).contDiffOn.smul (hK.1.comp hG.contDiffOn ?_)).congr ?_
    · exact fun _ hp => ⟨hp.1.1.1, hp.2, hp.1.1.2.1⟩
    · intro p hp
      exact ite_eq_left hp.2
  have hFC : ContDiffOn ℝ (⊤ : ℕ∞) F C :=
    contDiffOn_const.congr fun _ hp => zeroExtendedLagKernel_eq_zero_of_lag_lt ha₀ hp _ _
  intro p hp
  by_cases h : p ∈ B
  · exact (hFD p ⟨hp, h⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hB.mem_nhds h)))
  · have hpC : p ∈ C := (sub_nonpos.mpr (le_of_not_gt h)).trans_lt hδ
    exact (hFC p hpC).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (hC.mem_nhds hpC))

/-- Internal. The source derivative of the extended kernel is jointly smooth on the same
domain as the kernel. -/
theorem contDiffOn_sourceDeriv_zeroExtendedLagKernel
    {A : ℝ → (Torus2 → E) → Torus2 → E} {K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hK : IsFundamentalSolOn A T K) {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × (ℝ × (Fin 2 → ℝ))) × (Fin 2 → ℝ) =>
        torusTimeDeriv (zeroExtendedLagKernel K a p.1.2.1 (torusProj p.1.2.2)) p.1.1
          (torusProj p.2))
      ((Ioi (0 : ℝ) ×ˢ (Iic T ×ˢ (univ : Set (Fin 2 → ℝ)))) ×ˢ univ) := by
  let D : Set ((ℝ × Terminal) × Cover) := (Ioi 0 ×ˢ (Iic T ×ˢ univ)) ×ˢ univ
  let F (p : (ℝ × Terminal) × Cover) :=
    zeroExtendedLagKernel K a p.1.2.1 (torusProj p.1.2.2) p.1.1 (torusProj p.2)
  let v : (ℝ × Terminal) × Cover := ((1, 0), 0)
  have hD : UniqueDiffOn ℝ D :=
    (isOpen_Ioi.uniqueDiffOn.prod ((uniqueDiffOn_Iic T).prod uniqueDiffOn_univ)).prod
      uniqueDiffOn_univ
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) F D := contDiffOn_zeroExtendedLagKernel hK ha hδ ha₀
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fderivWithin ℝ F D) D := hF.fderivWithin hD (by simp)
  refine ((ContinuousLinearMap.apply ℝ (E →L[ℝ] E) v).contDiff.comp_contDiffOn hd).congr ?_
  intro p hp
  have hline : HasDerivAt (fun s : ℝ => ((s, p.1.2), p.2)) v p.1.1 :=
    ((hasDerivAt_id p.1.1).prodMk (hasDerivAt_const p.1.1 p.1.2)).prodMk
      (hasDerivAt_const p.1.1 p.2)
  have hpos : ∀ᶠ s in 𝓝 p.1.1, s ∈ Ioi (0 : ℝ) := Ioi_mem_nhds hp.1.1
  have hmaps : ∀ᶠ s in 𝓝 p.1.1, ((s, p.1.2), p.2) ∈ D :=
    hpos.mono fun _ hs => ⟨⟨hs, hp.1.2⟩, hp.2⟩
  exact (((hF.differentiableOn (by simp) p hp).hasFDerivWithinAt).comp_hasDerivAt p.1.1
    hline hmaps).deriv

/-- Internal. Below the terminal time, the frozen weighted path integral agrees with
integration by parts on a fixed interval. The terminal boundary term vanishes. -/
theorem noisePathIntegral_eq_fixedUpper_zeroExtendedLagKernel
    (w : ℝ → TestDual E) (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)
    {a : ℝ → ℝ} {δ r t : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0)
    (hrt : r ≤ t) (htT : t ≤ T) (x : Torus2) :
    noisePathIntegral w (fun s y => a (t - s) • K s y t x) r t =
      -pairKernel (w r) (zeroExtendedLagKernel K a t x r) -
        ∫ s in r..T, pairKernel (w s) (torusTimeDeriv (zeroExtendedLagKernel K a t x) s) := by
  let J := zeroExtendedLagKernel K a t x
  have heq : EqOn (fun s y => a (t - s) • K s y t x) J (Icc r t) := by
    intro s hs
    funext y
    rcases hs.2.lt_or_eq with h | rfl
    · exact (ite_eq_left h).symm
    · simp [J, zeroExtendedLagKernel, ha₀ 0 ⟨le_rfl, hδ.le⟩]
  rw [noisePathIntegral_congr_of_eqOn_Icc w hrt heq]
  have hzero : ∀ s ∈ Icc t T, ∀ y, J s y = 0 := fun _ hs _ => ite_eq_right (not_lt_of_ge hs.1)
  rw [← noisePathIntegral_eq_of_zero_upper_strip w J hrt htT hzero]
  have hJT : J T = 0 := funext (hzero T ⟨htT, le_rfl⟩)
  have hpair : pairKernel (w T) (fun _ => (0 : E →L[ℝ] E)) = 0 := by
    simpa only [zero_smul] using pairKernel_smul_of_contDiff (w T) (fun _ => 0) contDiff_const 0
  simp only [noisePathIntegral, hJT, Pi.zero_def, hpair, zero_sub]
  rfl

/-- Internal. For every Wiener sample and positive lower cutoff, the weighted frozen
integral is jointly smooth in terminal time and space up to the horizon wherever the
terminal time exceeds the cutoff. -/
theorem contDiffOn_weightedNoisePathIntegral_cutoff
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {W : Ω → ℝ → TestDual E} (hW : IsCylindricalWiener 𝓕 P W) (ω : Ω)
    {A : ℝ → (Torus2 → E) → Torus2 → E} {K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hK : IsFundamentalSolOn A T K) {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0)
    {r : ℝ} (hr : 0 < r) (hrT : r < T) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      noisePathIntegral (W ω) (fun s y => a (z.1 - s) • K s y z.1 (torusProj z.2)) r z.1)
      (Ioc r T ×ˢ univ) := by
  let S : Set Terminal := Ioc r T ×ˢ univ
  let F (p : Terminal × ℝ) := zeroExtendedLagKernel K a p.1.1 (torusProj p.1.2) p.2
  let G (p : Terminal × ℝ) :=
    torusTimeDeriv (zeroExtendedLagKernel K a p.1.1 (torusProj p.1.2)) p.2
  let swap (p : (Terminal × ℝ) × Cover) : (ℝ × Terminal) × Cover :=
    ((p.1.2, p.1.1), p.2)
  have hs : ContDiff ℝ (⊤ : ℕ∞) swap := by fun_prop
  have hmap : MapsTo swap ((S ×ˢ Ioi 0) ×ˢ univ)
      ((Ioi 0 ×ˢ (Iic T ×ˢ (univ : Set Cover))) ×ˢ univ) := fun p hp =>
    ⟨⟨hp.1.2, ⟨hp.1.1.1.2, hp.1.1.2⟩⟩, hp.2⟩
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : (Terminal × ℝ) × Cover => F p.1 (torusProj p.2))
      ((S ×ˢ Ioi 0) ×ˢ univ) :=
    (contDiffOn_zeroExtendedLagKernel hK ha hδ ha₀).comp hs.contDiffOn hmap
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : (Terminal × ℝ) × Cover => G p.1 (torusProj p.2))
      ((S ×ˢ Ioi 0) ×ˢ univ) :=
    (contDiffOn_sourceDeriv_zeroExtendedLagKernel hK ha hδ ha₀).comp hs.contDiffOn hmap
  have hS : Convex ℝ S := (convex_Ioc _ _).prod convex_univ
  have hU : UniqueDiffOn ℝ S := (uniqueDiffOn_Ioc r T).prod uniqueDiffOn_univ
  have h₁ := (contDiffOn_pairKernel_fixed_interval hW ω hS hU hr hrT.le hF).1
  have h₂ := (contDiffOn_pairKernel_fixed_interval hW ω hS hU hr hrT.le hG).2
  exact (h₁.neg.sub h₂).congr fun z hz =>
    noisePathIntegral_eq_fixedUpper_zeroExtendedLagKernel (W ω) K hδ ha₀ hz.1.1.le hz.1.2 _

/-- Internal. Split at a positive intermediate time to bound all terminal jets of the
unweighted early-source kernel by the zeroth-order bound on its incoming factor. -/
theorem exists_bound_earlyKernel_terminalJets
    {A : ℝ → (Torus2 → E) → Torus2 → E} {K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hK : IsFundamentalSolOn A T K)
    (hComp : ∀ {s r t : ℝ}, 0 < s → s < r → r < t → t ≤ T → ∀ y x,
      K s y t x = ∫ w, (K r w t x).comp (K s y r w))
    (hBound : ∀ b ∈ Ioc (0 : ℝ) T, ∀ δ > 0, ∃ M : ℝ,
      ∀ {s t : ℝ}, 0 < s → t ∈ Icc b T → δ ≤ t - s → ∀ x y : Torus2, ‖K s y t x‖ ≤ M)
    {c b : ℝ} (hc : 0 < c) (hcb : c < b) (hb : b ≤ T) (k : ℕ) :
    ∃ M : ℝ, ∀ s ∈ Ioc (0 : ℝ) (c / 2), ∀ y : Torus2,
      ∀ z : ℝ × (Fin 2 → ℝ), z ∈ Icc b T ×ˢ Icc 0 (fun _ => 2 * Real.pi) →
        ‖iteratedFDerivWithin ℝ k (fun z : ℝ × (Fin 2 → ℝ) => K s y z.1 (torusProj z.2))
          (Ioc c T ×ˢ univ) z‖ ≤ M := by
  let Q : Set Terminal := Ioc c T ×ˢ univ
  let B : Set Cover := Icc 0 (fun _ => 2 * Real.pi)
  let S : Set Terminal := Icc b T ×ˢ B
  let G (p : Terminal × Cover) := K c (torusProj p.2) p.1.1 (torusProj p.1.2)
  have hU : UniqueDiffOn ℝ Q := (uniqueDiffOn_Ioc c T).prod uniqueDiffOn_univ
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) G (Q ×ˢ univ) := by
    let ins (p : Terminal × Cover) := (c, p.2, p.1.1, p.1.2)
    have hins : ContDiff ℝ (⊤ : ℕ∞) ins := by fun_prop
    exact hK.1.comp hins.contDiffOn (fun _ hp => ⟨hc, hp.1.1.1, hp.1.1.2⟩)
  let F := compactFamily (B := B) G (hG.continuousOn.mono fun _ hp => ⟨hp.1, mem_univ _⟩)
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) F Q :=
    contDiffOn_compactFamily ((convex_Ioc _ _).prod convex_univ) hU uniqueDiffOn_univ
      (subset_univ _) hG
  have hSQ : S ⊆ Q := fun _ hz => ⟨⟨hcb.trans_le hz.1.1, hz.1.2⟩, mem_univ _⟩
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  obtain ⟨N, hN⟩ := hS.exists_bound_of_continuousOn
    ((hF.continuousOn_iteratedFDerivWithin (m := k) (by simp) hU).mono hSQ)
  obtain ⟨D, hD⟩ := hBound c ⟨hc, hcb.le.trans hb⟩ (c / 2) (half_pos hc)
  let cell : Set Cover := univ.pi fun _ => Ioc 0 (2 * Real.pi)
  have hcell : MeasurableSet cell := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hsub : cell ⊆ B := fun _ hy => ⟨fun i => (hy i (mem_univ _)).1.le,
    fun i => (hy i (mem_univ _)).2⟩
  let ν := (volume : Measure Cover).restrict cell
  let μ := ν.comap ((↑) : B → Cover)
  let finiteν : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [show ν = (volume : Measure Cover).restrict cell from rfl, Measure.restrict_apply_univ]
    exact (measure_mono hsub).trans_lt isCompact_Icc.measure_lt_top
  have hM : 0 ≤ max D 0 * μ.real univ := mul_nonneg (le_max_right _ _) ENNReal.toReal_nonneg
  refine ⟨max D 0 * μ.real univ * max N 0, fun s hs y z hz => ?_⟩
  obtain ⟨η, rfl⟩ := torusProj_surjective y
  let H (w : Cover) := K s (torusProj η) c (torusProj w)
  have hH : Continuous H := by
    let ins (w : Cover) := (s, η, c, w)
    have h : Continuous ins := by fun_prop
    exact hK.1.continuousOn.comp_continuous h
      (fun _ => ⟨hs.1, hs.2.trans_lt (half_lt_self hc), hcb.le.trans hb⟩)
  have hnorm (w : B) : ‖H w‖ ≤ max D 0 :=
    (hD hs.1 ⟨le_rfl, hcb.le.trans hb⟩ (by linarith [hs.2]) _ _).trans (le_max_left _ _)
  let J (u : C(B, E →L[ℝ] E)) (w : B) := (u w).comp (H w)
  have hJ (u : C(B, E →L[ℝ] E)) : Integrable (J u) μ :=
    (u.continuous.clm_comp (hH.comp continuous_subtype_val)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  let L : C(B, E →L[ℝ] E) →ₗ[ℝ] E →L[ℝ] E :=
    { toFun := fun u => ∫ w, J u w ∂μ
      map_add' := fun u v => by
        simpa only [J, ContinuousMap.add_apply, ContinuousLinearMap.add_comp] using
          integral_add (hJ u) (hJ v)
      map_smul' := fun q u => by
        simpa only [J, ContinuousMap.smul_apply, ContinuousLinearMap.smul_comp,
          RingHom.id_apply] using integral_smul q (J u) }
  have hL (u : C(B, E →L[ℝ] E)) : ‖L u‖ ≤ (max D 0 * μ.real univ) * ‖u‖ := by
    change ‖∫ w, J u w ∂μ‖ ≤ _
    rw [mul_right_comm]
    apply norm_integral_le_of_norm_le_const
    exact ae_of_all _ fun w => ((u w).opNorm_comp_le (H w)).trans
      (by
        rw [mul_comm]
        exact mul_le_mul (hnorm w) (u.norm_coe_le_norm w) (norm_nonneg _) (le_max_right _ _))
  let Lc := LinearMap.mkContinuous (E := C(B, E →L[ℝ] E)) (F := E →L[ℝ] E)
    (σ := RingHom.id ℝ) L (max D 0 * μ.real univ) hL
  have hLc : ‖Lc‖ ≤ max D 0 * μ.real univ := L.mkContinuous_norm_le hM hL
  have heq : EqOn (fun p : Terminal => K s (torusProj η) p.1 (torusProj p.2)) (Lc ∘ F) Q := by
    intro p hp
    let g (w : Torus2) := (K c w p.1 (torusProj p.2)).comp (K s (torusProj η) c w)
    have hg₁ : Continuous (fun w : Cover => G (p, w)) :=
      hG.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        (fun _ => ⟨hp, mem_univ _⟩)
    have hg : Continuous g := continuous_of_continuous_comp_torusProj (hg₁.clm_comp hH)
    have hpres : MeasurePreserving torusProj ν volume := measurePreserving_torusProj_periodCell
    have hAe : B =ᵐ[ν] univ := ae_eq_univ.mpr ((ae_restrict_mem hcell).mono hsub)
    change K s (torusProj η) p.1 (torusProj p.2) = Lc (F p)
    rw [hComp hs.1 (hs.2.trans_lt (half_lt_self hc)) hp.1.1 hp.1.2]
    change (∫ w, g w) = ∫ w : B, J (F p) w ∂μ
    rw [← hpres.map_eq, integral_map hpres.measurable.aemeasurable hg.aestronglyMeasurable]
    rw [← setIntegral_univ, ← setIntegral_congr_set hAe]
    rw [← integral_subtype_comap (μ := ν) measurableSet_Icc (fun w => g (torusProj w))]
    apply integral_congr_ae
    exact ae_of_all _ fun w => by simp only [J, F, compactFamily_apply _ hp, G, H, g]
  rw [iteratedFDerivWithin_congr heq (hSQ hz) k,
    Lc.iteratedFDerivWithin_comp_left (hF z (hSQ hz)) hU (hSQ hz) (by simp)]
  exact (Lc.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul hLc ((hN z hz).trans (le_max_left _ _)) (norm_nonneg _) hM)

end YangMillsGlobal.Proofs

end
