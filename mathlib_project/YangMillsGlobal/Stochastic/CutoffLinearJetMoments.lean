/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffEnhancementRealizations

import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Order.ProjIcc
import YangMillsGlobal.Frozen.Renorm.MollifierClassNonempty
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.MixedDerivativeBounds
import YangMillsGlobal.LocalTheory.SchauderKernelRows
import YangMillsGlobal.LocalTheory.SpaceTimeWordCalculus
import YangMillsGlobal.LocalTheory.WeightedSpaces
import YangMillsGlobal.Stochastic.CylindricalKernelLollipopBase
import YangMillsGlobal.Stochastic.CylindricalNoiseSpaceTimeIntegral
import YangMillsGlobal.Stochastic.CylindricalTerminalBandDerivativeBounds
import YangMillsGlobal.Stochastic.CylindricalHiggsTerminalBandDerivativeBounds
import YangMillsGlobal.YMFlow.TorusCalculus
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantSmoothing

/-! # Gaussian rows and terminal interval estimates for cutoff linear blocks -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

private abbrev JetPoint := ℝ × (Fin 2 → ℝ)
private abbrev jetSlab (T : ℝ) : Set JetPoint := Ioc 0 T ×ˢ univ

section WordExpansion

open scoped ContDiff

variable {𝔤 E : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private def wordDirection (a : Option (Fin 2)) : JetPoint :=
  a.elim (1, 0) fun i => (0, Pi.single i 1)

private noncomputable def wordAction (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (a : Option (Fin 2)) (z : JetPoint) : E →L[ℝ] E :=
  a.elim 0 fun i => act.toContinuousBilinearMap (B z.1 (torusProj z.2) i)

private theorem contDiffOn_wordAction (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ} (hB : LiftSmooth T B) (a : Option (Fin 2)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (wordAction act B a) (jetSlab T) := by
  cases a with
  | none => exact contDiffOn_const
  | some i =>
    exact act.toContinuousBilinearMap.contDiff.comp_contDiffOn
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp_contDiffOn hB)

private theorem spaceTimeDerivativeWord_cons_lift (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ} (hB : LiftSmooth T B)
    {f : ℝ → Torus2 → E} (hf : LiftSmooth T f) (a : Option (Fin 2))
    (w : List (Option (Fin 2))) {z : JetPoint} (hz : z ∈ jetSlab T) :
    let g := fun u : JetPoint => spaceTimeDerivativeWord act B T f w u.1 (torusProj u.2)
    spaceTimeDerivativeWord act B T f (a :: w) z.1 (torusProj z.2) =
      fderivWithin ℝ g (jetSlab T) z (wordDirection a) + wordAction act B a z (g z) := by
  intro g
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) g (jetSlab T) :=
    contDiffOn_spaceTimeDerivativeWord act hB hf w
  have hd := (hg.differentiableOn (by simp) z hz).hasFDerivWithinAt
  rcases z with ⟨t, x⟩
  cases a with
  | none =>
    have hline : HasDerivAt (fun s : ℝ => (s, x)) (1, 0) t := by
      simpa using (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).hasDerivAt
    have hmaps : MapsTo (fun s : ℝ => (s, x)) (Ioc 0 T) (jetSlab T) :=
      fun _ hs => ⟨hs, mem_univ _⟩
    have h := (hd.comp_hasDerivWithinAt t hline.hasDerivWithinAt hmaps).derivWithin
      (uniqueDiffOn_Ioc 0 T t hz.1)
    change derivWithin (fun s => g (s, x)) (Ioc 0 T) t = _ at h
    simpa only [g, Function.comp_apply, spaceTimeDerivativeWord, wordDirection, wordAction,
      Option.elim_none, zero_apply, add_zero] using h
  | some i =>
    have hmaps : ∀ᶠ y in 𝓝 x, (t, y) ∈ jetSlab T :=
      Eventually.of_forall fun _ => ⟨hz.1, mem_univ _⟩
    have h := hd.comp_hasFDerivAt x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x) hmaps
    have h' : HasFDerivAt (spaceTimeDerivativeWord act B T f w t ∘ torusProj) _ x := h
    simp only [spaceTimeDerivativeWord, covD, wordDirection, wordAction, Option.elim_some]
    rw [torusPartial_torusProj h'.differentiableAt, h'.fderiv]
    rfl

/-- Internal. Every terminal covariant word is a finite sum of ordinary jets with
smooth operator-valued coefficients on the positive slab, including its right face. -/
theorem exists_spaceTimeDerivativeWord_jetExpansion (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ} (hB : LiftSmooth T B)
    (w : List (Option (Fin 2))) :
    ∃ (ι : Type) (hι : Fintype ι) (k : ι → ℕ)
      (v : ∀ i, Fin (k i) → ℝ × (Fin 2 → ℝ))
      (C : ι → (ℝ × (Fin 2 → ℝ)) → E →L[ℝ] E),
      letI := hι
      (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (C i) (Ioc 0 T ×ˢ univ)) ∧
      ∀ (f : ℝ → Torus2 → E), LiftSmooth T f → ∀ z ∈ Ioc 0 T ×ˢ univ,
        spaceTimeDerivativeWord act B T f w z.1 (torusProj z.2) =
          ∑ i, C i z (iteratedFDerivWithin ℝ (k i)
            (fun u : ℝ × (Fin 2 → ℝ) => f u.1 (torusProj u.2)) (Ioc 0 T ×ˢ univ) z (v i)) := by
  have hQ : UniqueDiffOn ℝ (jetSlab T) := (uniqueDiffOn_Ioc _ _).prod uniqueDiffOn_univ
  induction w with
  | nil =>
    refine ⟨Unit, inferInstance, fun _ => 0, fun _ => Fin.elim0,
      fun _ _ => ContinuousLinearMap.id ℝ E, fun _ => contDiffOn_const, ?_⟩
    intro f _ z _
    simp only [spaceTimeDerivativeWord, Fintype.sum_unique, iteratedFDerivWithin_zero_apply,
      ContinuousLinearMap.id_apply]
  | cons a w ih =>
    obtain ⟨ι, hι, k, v, C, hC, hEq⟩ := ih
    let := hι
    let e := wordDirection a
    let A := wordAction act B a
    let D (i : ι) (z : JetPoint) :=
      fderivWithin ℝ (C i) (jetSlab T) z e + (A z).comp (C i z)
    let k' : ι ⊕ ι → ℕ := Sum.elim k (fun i => k i + 1)
    let v' (i : ι ⊕ ι) : Fin (k' i) → JetPoint :=
      match i with
      | .inl i => v i
      | .inr i => Fin.cons e (v i)
    let C' : (ι ⊕ ι) → JetPoint → E →L[ℝ] E := Sum.elim D C
    have hA := contDiffOn_wordAction act hB a
    have hSmooth (i : ι) : ContDiffOn ℝ (⊤ : ℕ∞) (D i) (jetSlab T) :=
      (((hC i).fderivWithin (m := (⊤ : ℕ∞)) hQ (by simp)).clm_apply contDiffOn_const).add
        (hA.clm_comp (hC i))
    refine ⟨ι ⊕ ι, inferInstance, k', v', C', ?_, ?_⟩
    · rintro (i | i)
      · exact hSmooth i
      · exact hC i
    · intro f hf z hz
      let g (u : JetPoint) := spaceTimeDerivativeWord act B T f w u.1 (torusProj u.2)
      let f' (u : JetPoint) := f u.1 (torusProj u.2)
      have hf' : ContDiffOn ℝ (⊤ : ℕ∞) f' (jetSlab T) := hf
      let J (i : ι) := iteratedFDerivWithin ℝ (k i) f' (jetSlab T)
      let L (i : ι) (u : JetPoint) := J i u (v i)
      let M (i : ι) :=
        (C i z).comp ((fderivWithin ℝ (J i) (jetSlab T) z).flipMultilinear (v i)) +
          (fderivWithin ℝ (C i) (jetSlab T) z).flip (L i z)
      have hTerm (i : ι) : HasFDerivWithinAt (fun u => C i u (L i u)) (M i) (jetSlab T) z := by
        have hk : (k i : ℕ∞ω) < (⊤ : ℕ∞) := by exact_mod_cast ENat.natCast_lt_top (k i)
        have hJ := (hf'.differentiableOn_iteratedFDerivWithin
          hk hQ z hz).hasFDerivWithinAt
        exact (((hC i).differentiableOn (by simp) z hz).hasFDerivWithinAt).clm_apply
          (hJ.continuousMultilinear_apply_const (v i))
      have hDeriv : HasFDerivWithinAt g (∑ i, M i) (jetSlab T) z :=
        (HasFDerivWithinAt.fun_sum fun i _ => hTerm i).congr' (hEq f hf) hz
      have hNext (i : ι) : (fderivWithin ℝ (J i) (jetSlab T) z e) (v i) =
          iteratedFDerivWithin ℝ (k i + 1) f' (jetSlab T) z (Fin.cons e (v i)) := by
        rw [iteratedFDerivWithin_succ_apply_left, Fin.cons_zero, Fin.tail_cons]
      rw [spaceTimeDerivativeWord_cons_lift act hB hf a w hz]
      change fderivWithin ℝ g (jetSlab T) z e + A z (g z) =
        ∑ i, C' i z (iteratedFDerivWithin ℝ (k' i) f' (jetSlab T) z (v' i))
      rw [hDeriv.fderivWithin (hQ z hz), show g z = ∑ i, C i z (L i z) from hEq f hf z hz,
        sum_apply, map_sum, Fintype.sum_sum_type, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change C i z ((fderivWithin ℝ (J i) (jetSlab T) z e) (v i)) +
          (fderivWithin ℝ (C i) (jetSlab T) z e) (L i z) + A z (C i z (L i z)) =
        D i z (L i z) + C i z
          (iteratedFDerivWithin ℝ (k i + 1) f' (jetSlab T) z (Fin.cons e (v i)))
      rw [hNext]
      simp only [D, add_apply, ContinuousLinearMap.comp_apply]
      ac_rfl

private theorem spaceTimeDerivativeWord_operator_apply
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (act : 𝔤 →ₗ[ℝ] F →ₗ[ℝ] F) {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ}
    (hB : LiftSmooth T B) {f : ℝ → Torus2 → F →L[ℝ] F} (hf : LiftSmooth T f)
    (u : F) (w : List (Option (Fin 2))) :
    ∀ z ∈ jetSlab T, spaceTimeDerivativeWord (kernelTerminalAction act) B T f w
      z.1 (torusProj z.2) u =
        spaceTimeDerivativeWord act B T (fun t x => f t x u) w z.1 (torusProj z.2) := by
  let L := ContinuousLinearMap.apply ℝ F u
  have hf' : LiftSmooth T (fun t x => f t x u) := L.contDiff.comp_contDiffOn hf
  induction w with
  | nil => intros; rfl
  | cons a w ih =>
    intro z hz
    let g (v : JetPoint) :=
      spaceTimeDerivativeWord (kernelTerminalAction act) B T f w v.1 (torusProj v.2)
    let g' (v : JetPoint) :=
      spaceTimeDerivativeWord act B T (fun t x => f t x u) w v.1 (torusProj v.2)
    have hg : ContDiffOn ℝ (⊤ : ℕ∞) g (jetSlab T) :=
      contDiffOn_spaceTimeDerivativeWord (kernelTerminalAction act) hB hf w
    have hEq : EqOn g' (L ∘ g) (jetSlab T) := fun v hv => (ih v hv).symm
    have hfd := (L.hasFDerivAt.comp_hasFDerivWithinAt z
      ((hg.differentiableOn (by simp) z hz).hasFDerivWithinAt)).congr' hEq hz
    rw [spaceTimeDerivativeWord_cons_lift (kernelTerminalAction act) hB hf a w hz,
      spaceTimeDerivativeWord_cons_lift act hB hf' a w hz]
    change ((fderivWithin ℝ g (jetSlab T) z (wordDirection a) +
      wordAction (kernelTerminalAction act) B a z (g z)) : F →L[ℝ] F) u =
        fderivWithin ℝ g' (jetSlab T) z (wordDirection a) + wordAction act B a z (g' z)
    rw [hfd.fderivWithin (((uniqueDiffOn_Ioc _ _).prod uniqueDiffOn_univ) z hz),
      add_apply, ContinuousLinearMap.comp_apply, show g' z = (g z) u from (ih z hz).symm]
    cases a <;> rfl

end WordExpansion

section SmoothKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem zeroExtended_band_eq (K : OperatorKernel E)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (g : ℝ → ℝ) (N t s : ℝ) (x y : Torus2) :
    zeroExtendedLagKernel K (fun v => g v * dyadicCutoffN χ N v) t x s y =
      g (t - s) • dyadicKernel K χ N t x s y := by
  by_cases h : s < t
  · simp only [zeroExtendedLagKernel, ite_eq_left h, dyadicKernel, mul_smul]
  · have hz : dyadicCutoffN χ N (t - s) = 0 := by
      change χ (N ^ 2 * (t - s)) = 0
      by_contra hn
      have hc := (hχ.2.2.1 hn).1
      exact (by norm_num : ¬ (1 / 16 : ℝ) ≤ 0)
        (hc.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr (le_of_not_gt h))))
    simp only [zeroExtendedLagKernel, ite_eq_right h, dyadicKernel, hz, zero_smul, smul_zero]

omit [FiniteDimensional ℝ E] in
private theorem liftSmooth_dyadicKernel_smul (K : OperatorKernel E) {T : ℝ}
    (hK : IsPositiveGapSmooth K T) {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (N : ℝ) {s : ℝ} (hs : 0 < s) (y : Torus2) :
    LiftSmooth T (fun t x => g (t - s) • dyadicKernel K χ N t x s y) := by
  obtain ⟨η, rfl⟩ := torusProj_surjective y
  let F (z : JetPoint) := g (z.1 - s) • dyadicKernel K χ N z.1 (torusProj z.2) s (torusProj η)
  let lag (z : JetPoint) := N ^ 2 * (z.1 - s)
  let A : Set JetPoint := Prod.fst ⁻¹' Ioi s
  let D : Set JetPoint := lag ⁻¹' Iio (1 / 16)
  have hlag : ContDiff ℝ (⊤ : ℕ∞) lag :=
    contDiff_const.mul (contDiff_fst.sub contDiff_const)
  have hA : IsOpen A := isOpen_Ioi.preimage continuous_fst
  have hD : IsOpen D := isOpen_Iio.preimage hlag.continuous
  have hFA : ContDiffOn ℝ (⊤ : ℕ∞) F (jetSlab T ∩ A) := by
    have hbd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z : JetPoint => K s (torusProj η) z.1 (torusProj z.2)) (jetSlab T ∩ A) :=
      hK.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
        (fun _ hz => ⟨hs, hz.2, hz.1.1.2⟩)
    exact ((hg.comp (contDiff_fst.sub contDiff_const)).contDiffOn).smul
      ((hχ.1.comp hlag).contDiffOn.smul hbd)
  have hFD : ContDiffOn ℝ (⊤ : ℕ∞) F (jetSlab T ∩ D) := by
    refine (contDiffOn_const (c := (0 : E →L[ℝ] E))).congr fun z hz => ?_
    have h : χ (lag z) = 0 := by
      by_contra hn
      exact (not_le_of_gt hz.2) (hχ.2.2.1 hn).1
    change g (z.1 - s) • (χ (lag z) • _) = (0 : E →L[ℝ] E)
    rw [h, zero_smul, smul_zero]
  change ContDiffOn ℝ (⊤ : ℕ∞) F (jetSlab T)
  apply contDiffOn_of_locally_contDiffOn
  intro z hz
  by_cases h : s < z.1
  · exact ⟨A, hA, h, hFA⟩
  · have h' : lag z < 1 / 16 :=
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr (le_of_not_gt h))).trans_lt
        (by norm_num)
    exact ⟨D, hD, h', hFD⟩

end SmoothKernel

section ClosedRows

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E}

omit [FiniteDimensional ℝ E] in
/-- Internal. Rows with disjoint translates of a lag window are orthogonal. -/
theorem inner_eq_zero_of_ae_lag_support
    {F G : cylindricalIntervalClosure E} {s t R : ℝ}
    (hF : ∀ᵐ z ∂(volume : Measure (ℝ × Torus2)),
      s - z.1 ∉ Icc 0 R → (F : Lp E 2 volume) z = 0)
    (hG : ∀ᵐ z ∂(volume : Measure (ℝ × Torus2)),
      t - z.1 ∉ Icc 0 R → (G : Lp E 2 volume) z = 0)
    (hgap : R < |t - s|) :
    inner ℝ F G = 0 := by
  let μ : Measure (ℝ × Torus2) := volume
  change inner ℝ (F : Lp E 2 μ) (G : Lp E 2 μ) = 0
  rw [L2.inner_def, ← integral_zero (α := ℝ × Torus2) (G := ℝ) (μ := volume)]
  apply integral_congr_ae
  filter_upwards [hF, hG] with z hzF hzG
  by_cases hs : s - z.1 ∈ Icc 0 R
  · have ht : t - z.1 ∉ Icc 0 R := by
      intro ht
      exact hgap.not_ge (abs_le.2 ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩)
    rw [hzG ht, inner_zero_right]
  · rw [hzF hs, inner_zero_left]

/-- Internal. A continuous family of closed Wiener rows with a common lag width has
Gaussian interval moments with the overlap gain. The samplewise integral is integrable
on the probability space and agrees with the Wiener integral of the integrated rows. -/
theorem exists_wiener_lagRow_interval_moments
    [MeasurableSpace E] [BorelSpace E] (hW : IsCylindricalWiener 𝓕 P W) {T R M : ℝ}
    (hT : 0 ≤ T) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (F : ℝ → Fin (Module.finrank ℝ E) → cylindricalIntervalClosure E)
    (hCont : ∀ j, ContinuousOn (fun t => F t j) (Icc 0 T))
    (hBound : ∀ t ∈ Icc 0 T, ∀ j, ‖F t j‖ ^ 2 ≤ M)
    (hSupport : ∀ t ∈ Icc 0 T, ∀ j, ∀ᵐ z ∂(volume : Measure (ℝ × Torus2)),
      t - z.1 ∉ Icc 0 R → (F t j : Lp E 2 volume) z = 0) :
    ∃ X : ℝ × Ω → E, Measurable X ∧
      (∀ t ∈ Icc 0 T, (fun ω => X (t, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (F t)) ∧
      ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T →
        let J j := ∫ t in Ioc a b, F t j
        (∀ᵐ ω ∂P, IntervalIntegrable (fun t => X (t, ω)) volume a b ∧
          (∫ t in a..b, X (t, ω)) = hW.cylindricalVectorIntegral J ω) ∧
        Integrable (fun ω => ∫ t in a..b, X (t, ω)) P ∧
        AEStronglyMeasurable (fun ω => ∫ t in a..b, X (t, ω)) P ∧
        ∀ p : ℝ, 2 ≤ p →
          eLpNorm (fun ω => ∫ t in a..b, X (t, ω)) (ENNReal.ofReal p) P ≤
            ENNReal.ofReal (Real.sqrt ((p + 2) * (Module.finrank ℝ E : ℝ) *
              ((b - a) * min (b - a) (2 * R) * M))) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : CompleteSpace (cylindricalIntervalClosure E) :=
    (cylindricalIntervalSteps E).isClosed_topologicalClosure.completeSpace_coe
  obtain ⟨X, hX, hFixed, hInterval⟩ :=
    hW.exists_measurable_cylindricalVectorIntegral_timeIntegral hT F hCont
  refine ⟨X, hX, hFixed, ?_⟩
  intro a b ha hab hb J
  have hSub : Ioc a b ⊆ Icc 0 T := fun _ ht => ⟨ha.trans ht.1.le, ht.2.trans hb⟩
  have hSq (j : Fin (Module.finrank ℝ E)) :
      ‖J j‖ ^ 2 ≤ (b - a) * min (b - a) (2 * R) * M := by
    have hInt := ((hCont j).integrableOn_compact (μ := volume) isCompact_Icc).mono_set hSub
    exact norm_setIntegral_Ioc_sq_le_of_inner_eq_zero hab hR hM hInt
      (fun t ht => hBound t (hSub ht) j) (fun s hs t ht hgap =>
        inner_eq_zero_of_ae_lag_support (hSupport s (hSub hs) j) (hSupport t (hSub ht) j) hgap)
  have hEq := hInterval ha hab hb
  have hAe : (fun ω => ∫ t in a..b, X (t, ω)) =ᵐ[P] hW.cylindricalVectorIntegral J :=
    hEq.mono fun _ hω => hω.2
  have hInt := ((hW.memLp_cylindricalVectorIntegral J).integrable (by norm_num)).congr hAe.symm
  refine ⟨hEq, hInt, hInt.aestronglyMeasurable, fun p hp => ?_⟩
  rw [eLpNorm_congr_ae hAe]
  exact hW.eLpNorm_cylindricalVectorIntegral_le_of_cutoffRows J hp hSq

end ClosedRows

section Jets

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Internal. Ordinary terminal differentiation of any order preserves the closed lag support,
including at the terminal face. -/
theorem cutoffBandKernelJet_eq_zero_of_not_mem_lag
    (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (ρ : ℝ → ℝ) (T : ℝ) (m j : ℕ)
    {k : ℕ} (v : Fin k → ℝ × (Fin 2 → ℝ)) {z : ℝ × (Fin 2 → ℝ)}
    (hz : z.1 ∈ Ioc 0 T) {s : ℝ} (y : Torus2)
    (hlag : ((2 : ℝ) ^ j) ^ 2 * (z.1 - s) ∉ Icc (1 / 16 : ℝ) 16) :
    cutoffBandKernelJet K χ ρ T m j v z s y = 0 := by
  let Q := Ioc (0 : ℝ) T ×ˢ (univ : Set (Fin 2 → ℝ))
  let L (w : ℝ × (Fin 2 → ℝ)) := ((2 : ℝ) ^ j) ^ 2 * (w.1 - s)
  have hL : Continuous L := continuous_const.mul (continuous_fst.sub continuous_const)
  have hEq : (fun w : ℝ × (Fin 2 → ℝ) =>
      zeroExtendedLagKernel K (fun u => rhoEps ρ (((2 : ℝ) ^ m)⁻¹) u *
        dyadicCutoffN χ ((2 : ℝ) ^ j) u) w.1 (torusProj w.2) s y) =ᶠ[𝓝[Q] z] 0 := by
    have hOpen : IsOpen (L ⁻¹' (Icc (1 / 16 : ℝ) 16)ᶜ) :=
      isClosed_Icc.isOpen_compl.preimage hL
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hOpen.mem_nhds hlag)] with w hw
    have hc : χ (L w) = 0 := by
      by_contra h
      exact hw (hχ.2.2.1 h)
    change χ (((2 : ℝ) ^ j) ^ 2 * (w.1 - s)) = 0 at hc
    by_cases h : s < w.1 <;> simp [zeroExtendedLagKernel, dyadicCutoffN, h, hc]
  have hzQ : z ∈ Q := ⟨hz, mem_univ _⟩
  unfold cutoffBandKernelJet
  rw [hEq.iteratedFDerivWithin_eq (hEq.eq_of_nhdsWithin hzQ) k]
  simp only [iteratedFDerivWithin_zero, Pi.zero_apply, zero_apply]

end Jets

section RowMass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem norm_sq_of_ae_lagGaussian_row
    {K : ℝ → Torus2 → E →L[ℝ] E} {x : Torus2} {t N c M : ℝ}
    (hN : 0 < N) (hc : 0 < c)
    (hK : ∀ s ∈ Ioc (0 : ℝ) t, ∀ y : Torus2,
      ‖K s y‖ ≤ M * N ^ 2 * (Icc (1 / 16 : ℝ) 16).indicator
        (fun _ => Real.exp (-(c * N ^ 2 * dist x y ^ 2))) (N ^ 2 * (t - s)))
    {F : cylindricalIntervalClosure E} {i : Fin (Module.finrank ℝ E)}
    (hF : (F : Lp E 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn K i 0 t) :
    ‖F‖ ^ 2 ≤ (16 * Real.pi / c) * M ^ 2 := by
  let μ : Measure (ℝ × Torus2) := volume
  let R := cylindricalKernelRowOn K i 0 t
  let W := Icc (t - 16 / N ^ 2) t
  let H (y : Torus2) := (M * N ^ 2 * Real.exp (-(c * N ^ 2 * dist x y ^ 2))) ^ 2
  let D := (32 * c * N ^ 2)⁻¹
  let B := (M * N ^ 2) ^ 2 * (32 * Real.pi * D)
  have hB : 0 ≤ B := by dsimp only [B, D]; positivity
  have hD : 0 < D := by dsimp only [D]; positivity
  have hH : (∫⁻ y, ENNReal.ofReal (H y)) ≤ ENNReal.ofReal B := by
    have he (y : Torus2) : H y = (M * N ^ 2) ^ 2 * Real.exp (-dist x y ^ 2 / (16 * D)) := by
      dsimp only [H, D]
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      field_simp
      ring
    have hC : Continuous (fun y : Torus2 => Real.exp (-dist x y ^ 2 / (16 * D))) :=
      Real.continuous_exp.comp (((continuous_const.dist continuous_id).pow 2).neg.div_const _)
    have hInt := ((hC.const_mul ((M * N ^ 2) ^ 2)).integrable_of_hasCompactSupport
      (μ := (volume : Measure Torus2)) (.of_compactSpace _))
    simp_rw [he]
    rw [← ofReal_integral_eq_lintegral_ofReal hInt
      (ae_of_all _ fun _ => mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)), integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (integral_exp_neg_dist_sq_le hD x) (sq_nonneg _))
  have hSlice (s : ℝ) : (∫⁻ y : Torus2, ‖R (s, y)‖ₑ ^ (2 : ℕ)) ≤
      W.indicator (fun _ => ENNReal.ofReal B) s := by
    by_cases hs : s ∈ Ioc (0 : ℝ) t
    · by_cases hlag : N ^ 2 * (t - s) ∈ Icc (1 / 16 : ℝ) 16
      · have hW : s ∈ W := by
          refine ⟨?_, hs.2⟩
          have hu : t - s ≤ 16 / N ^ 2 :=
            (le_div_iff₀ (pow_pos hN 2)).2 ((mul_comm _ _).trans_le hlag.2)
          linarith
        rw [indicator_of_mem hW]
        refine (lintegral_mono fun y => ?_).trans hH
        have hRow : ‖R (s, y)‖ ≤ ‖K s y‖ := by
          dsimp only [R, cylindricalKernelRowOn]
          rw [indicator_of_mem (show (s, y) ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) t from hs),
            cylindricalKernelRow_eq_adjoint]
          exact ((K s y).adjoint.le_opNorm _).trans_eq (by
            rw [ContinuousLinearMap.adjoint.norm_map,
              (stdOrthonormalBasis ℝ E).norm_eq_one, mul_one])
        have h := hRow.trans (hK s hs y)
        rw [indicator_of_mem hlag] at h
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h 2)
      · have hz (y : Torus2) : K s y = 0 := norm_le_zero_iff.mp
          (by simpa only [indicator_of_notMem hlag, mul_zero] using hK s hs y)
        have hR (y : Torus2) : R (s, y) = 0 := by
          dsimp only [R, cylindricalKernelRowOn]
          rw [indicator_of_mem (show (s, y) ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) t from hs),
            cylindricalKernelRow_eq_adjoint, hz]
          simp
        simp only [hR, enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
          lintegral_zero, zero_le]
    · have hR (y : Torus2) : R (s, y) = 0 :=
        indicator_of_notMem (show (s, y) ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) t from hs) _
      simp only [hR, enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), lintegral_zero, zero_le]
  have hMass : (∫⁻ u, ‖R u‖ₑ ^ (2 : ℕ) ∂μ) ≤ ENNReal.ofReal ((16 * Real.pi / c) * M ^ 2) := by
    dsimp only [μ]
    rw [Measure.volume_eq_prod]
    refine (lintegral_prod_le _).trans ((lintegral_mono hSlice).trans ?_)
    rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul hB]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [B, D, W]
    field_simp [hN.ne', hc.ne']
    ring_nf
    exact le_rfl
  let f : Lp E 2 μ := F
  have hMeas : AEStronglyMeasurable R μ := (Lp.aestronglyMeasurable f).congr hF
  have hp (z : ℝ≥0∞) : z ^ (2 : ℝ) = z ^ (2 : ℕ) := ENNReal.rpow_natCast z 2
  have hn : ‖F‖ₑ = (∫⁻ u, ‖R u‖ₑ ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ) := by
    change ‖f‖ₑ = _
    rw [Lp.enorm_def, eLpNorm_congr_ae hF,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hMeas,
      ENNReal.toReal_ofNat]
    simp only [hp]
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, hn, ← ENNReal.rpow_mul_natCast,
    show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one]
  exact hMass

end RowMass

section CutoffRows

variable {n : ℕ} {𝔤 V Ω : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}

local notation "Y" => NoiseSpace 𝔤 V
local notation "Conn" => OneFormVal 𝔤

private theorem ae_inner_sum_projected_integrals
    (I : Inputs S χ Ω) [IsProbabilityMeasure I.P]
    (hW : IsCylindricalWiener I.filtration I.P I.W)
    (F : Fin (Module.finrank ℝ Conn) → cylindricalIntervalClosure Conn)
    (G : Fin (Module.finrank ℝ V) → cylindricalIntervalClosure V) (a : Y) :
    let FC := cylindricalVectorTest F (innerSL ℝ a.fst)
    let GH := cylindricalVectorTest G (innerSL ℝ a.snd)
    let FC' := cylindricalIntervalClosureMap (connectionNoiseEmbedding (V := V)) FC
    let GH' := cylindricalIntervalClosureMap (higgsNoiseEmbedding (𝔤 := 𝔤)) GH
    (fun ω => inner ℝ a
      (yInl (hW.noiseConn.cylindricalVectorIntegral F ω) +
        yInr (hW.noiseHiggs.cylindricalVectorIntegral G ω))) =ᵐ[I.P]
      hW.cylindricalIntegration (FC' + GH') := by
  intro FC GH FC' GH'
  rw [map_add]
  filter_upwards [hW.noiseConn.ae_apply_cylindricalVectorIntegral F (innerSL ℝ a.fst),
    hW.noiseHiggs.ae_apply_cylindricalVectorIntegral G (innerSL ℝ a.snd),
    Lp.coeFn_add (hW.cylindricalIntegration FC') (hW.cylindricalIntegration GH')]
    with ω hC hH hadd
  rw [hadd, Pi.add_apply, hW.cylindricalIntegration_connectionEmbedding FC,
    hW.cylindricalIntegration_higgsEmbedding GH, inner_add_right]
  simpa [WithLp.prod_inner_apply, yInl, yInr, FC, GH] using congrArg₂ (· + ·) hC hH

private theorem ae_cutoffBandKernelJet_test_support
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (ρ : ℝ → ℝ) (H : ℝ)
    (m j k : ℕ) (v : Fin k → ℝ × (Fin 2 → ℝ)) (z : ℝ × (Fin 2 → ℝ))
    (hz : z.1 ∈ Ioc 0 H)
    (F : Fin (Module.finrank ℝ E) → cylindricalIntervalClosure E) (a : E)
    (hF : ∀ l, (F l : Lp E 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (cutoffBandKernelJet K χ ρ H m j v z) l 0 z.1) :
    ∀ᵐ u ∂(volume : Measure (ℝ × Torus2)),
      z.1 - u.1 ∉ Icc 0 (16 * ((((2 : ℝ) ^ j) ^ 2)⁻¹)) →
        (cylindricalVectorTest F (innerSL ℝ a) : Lp E 2 volume) u = 0 := by
  let J := cutoffBandKernelJet K χ ρ H m j v z
  filter_upwards [ae_cylindricalVectorTest_eq_adjoint J 0 z.1 F a hF] with u hu hLag
  rw [hu]
  have hOutside :
      ((2 : ℝ) ^ j) ^ 2 * (z.1 - u.1) ∉ Icc (1 / 16 : ℝ) 16 := by
    intro h
    have hp : 0 < ((2 : ℝ) ^ j) ^ 2 := by positivity
    apply hLag
    refine ⟨nonneg_of_mul_nonneg_right ((by norm_num : (0 : ℝ) ≤ 1 / 16).trans h.1) hp, ?_⟩
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ hp).2 (by simpa only [mul_comm] using h.2)
  have hZero : J u.1 u.2 = 0 :=
    cutoffBandKernelJet_eq_zero_of_not_mem_lag K hχ ρ H m j v hz u.2 hOutside
  by_cases h : u ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) z.1
  · rw [indicator_of_mem h, hZero]
    simp
  · rw [indicator_of_notMem h]

/-- Internal. Each scalar test of an actual terminal jet is one centered Gaussian
Wiener integral on the joint noise space. Its deterministic row has the original lag support. -/
theorem exists_cutoffLinearJet_test_lagRow (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (m j k : ℕ) (v : Fin k → ℝ × (Fin 2 → ℝ))
    (z : ℝ × (Fin 2 → ℝ)) (hz : z.1 ∈ Ioc 0 I.T) (a : Y) :
    letI : IsProbabilityMeasure I.P := hI.1
    ∃ F : cylindricalIntervalClosure Y,
      (fun ω => inner ℝ a (cutoffLinearJet I ϰ m j v ω z)) =ᵐ[I.P]
        hI.2.1.cylindricalIntegration F ∧
      HasLaw (fun ω => inner ℝ a (cutoffLinearJet I ϰ m j v ω z))
        (gaussianReal 0 (Real.toNNReal (‖F‖ ^ 2))) I.P ∧
      ∀ᵐ u ∂(volume : Measure (ℝ × Torus2)),
        z.1 - u.1 ∉ Icc 0 (16 * ((((2 : ℝ) ^ j) ^ 2)⁻¹)) →
          (F : Lp Y 2 volume) u = 0 := by
  let : IsProbabilityMeasure I.P := hI.1
  obtain ⟨F, G, hF, hG, hJet⟩ :=
    exists_ae_cutoffLinearJet_rows I hχ hT₀ hκ₁ hI m j k v z hz
  let hW := hI.2.1
  let FC := cylindricalVectorTest F (innerSL ℝ a.fst)
  let GH := cylindricalVectorTest G (innerSL ℝ a.snd)
  let FC' := cylindricalIntervalClosureMap (connectionNoiseEmbedding (V := V)) FC
  let GH' := cylindricalIntervalClosureMap (higgsNoiseEmbedding (𝔤 := 𝔤)) GH
  have hEq : (fun ω => inner ℝ a (cutoffLinearJet I ϰ m j v ω z)) =ᵐ[I.P]
      hW.cylindricalIntegration (FC' + GH') := by
    filter_upwards [hJet, ae_inner_sum_projected_integrals I hW F G a] with ω hω hw
    exact (congrArg (inner ℝ a) hω).trans hw
  refine ⟨FC' + GH', hEq, (hW.hasLaw_cylindricalIntegration (FC' + GH')).congr hEq, ?_⟩
  have hC := ae_cutoffBandKernelJet_test_support I.q hχ I.ρ I.T m j k v z hz F a.fst hF
  have hH := ae_cutoffBandKernelJet_test_support I.p hχ I.ρ I.T m j k v z hz G a.snd hG
  have hC' := ae_cylindricalIntervalClosureMap_zero (connectionNoiseEmbedding (V := V)) FC _ hC
  have hH' := ae_cylindricalIntervalClosureMap_zero (higgsNoiseEmbedding (𝔤 := 𝔤)) GH _ hH
  let μ : Measure (ℝ × Torus2) := volume
  change ∀ᵐ u ∂μ, _ → ((FC' : Lp Y 2 μ) + (GH' : Lp Y 2 μ)) u = 0
  filter_upwards [hC', hH', Lp.coeFn_add (FC' : Lp Y 2 μ) (GH' : Lp Y 2 μ)]
    with u hCu hHu hAdd hu
  rw [hAdd, Pi.add_apply, hCu hu, hHu hu, add_zero]

private theorem cutoffBandKernelJet_zero_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (ρ : ℝ → ℝ) (T : ℝ) (m j : ℕ)
    (v : Fin 0 → ℝ × (Fin 2 → ℝ)) (z : ℝ × (Fin 2 → ℝ)) (s : ℝ) (y : Torus2) :
    cutoffBandKernelJet K χ ρ T m j v z s y =
      lagLocalizedCovariantHeatKernel K ρ χ (((2 : ℝ) ^ m)⁻¹) ((2 : ℝ) ^ j)
        z.1 (torusProj z.2) s y := by
  rw [cutoffBandKernelJet, iteratedFDerivWithin_zero_apply]
  by_cases h : s < z.1
  · simp only [zeroExtendedLagKernel, ite_eq_left h, dyadicCutoffN,
      lagLocalizedCovariantHeatKernel]
  · rw [zeroExtendedLagKernel, ite_eq_right h]
    symm
    apply lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem K hχ.2.2.1
    intro hu
    exact (by norm_num : ¬ (1 / 16 : ℝ) ≤ 0)
      (hu.1.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr (le_of_not_gt h))))

private theorem adjoint_yEndSum_apply (A : Conn →L[ℝ] Conn) (B : V →L[ℝ] V) (a : Y) :
    (yEndSum A B).adjoint a =
      connectionNoiseEmbedding (V := V) (A.adjoint a.fst) +
      higgsNoiseEmbedding (𝔤 := 𝔤) (B.adjoint a.snd) := by
  apply ext_inner_right ℝ
  intro b
  rw [ContinuousLinearMap.adjoint_inner_left, inner_add_left]
  change inner ℝ a (WithLp.toLp 2 (A b.fst, B b.snd)) =
    inner ℝ (WithLp.toLp 2 (A.adjoint a.fst, (0 : V))) b +
      inner ℝ (WithLp.toLp 2 ((0 : Conn), B.adjoint a.snd)) b
  simp only [WithLp.prod_inner_apply, inner_zero_left, add_zero, zero_add,
    ContinuousLinearMap.adjoint_inner_left]
  rfl

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem yEndSum_apply_split (A : Conn →L[ℝ] Conn) (B : V →L[ℝ] V) (u : Y) :
    yEndSum A B u = yInl (A u.fst) + yInr (B u.snd) := by
  apply WithLp.ofLp_injective 2
  change (A u.fst, B u.snd) = (A u.fst, (0 : V)) + ((0 : Conn), B u.snd)
  simp

private theorem exists_cutoffLinearJet_test_windowedAdjoint
    (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (m j k : ℕ) (v : Fin k → JetPoint)
    (z : JetPoint) (hz : z ∈ jetSlab I.T) (a : Y) :
    letI : IsProbabilityMeasure I.P := hI.1
    ∃ F : cylindricalIntervalClosure Y,
      (fun ω => inner ℝ a (cutoffLinearJet I ϰ m j v ω z)) =ᵐ[I.P]
        hI.2.1.cylindricalIntegration F ∧
      (F : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        (Prod.fst ⁻¹' Ioc (0 : ℝ) z.1).indicator (fun u =>
          (yEndSum (cutoffBandKernelJet I.q χ I.ρ I.T m j v z u.1 u.2)
            (cutoffBandKernelJet I.p χ I.ρ I.T m j v z u.1 u.2)).adjoint a) := by
  let : IsProbabilityMeasure I.P := hI.1
  obtain ⟨F, G, hF, hG, hJet⟩ :=
    exists_ae_cutoffLinearJet_rows I hχ hT₀ hκ₁ hI m j k v z hz.1
  let hW := hI.2.1
  let FC := cylindricalVectorTest F (innerSL ℝ a.fst)
  let GH := cylindricalVectorTest G (innerSL ℝ a.snd)
  let eC := connectionNoiseEmbedding (𝔤 := 𝔤) (V := V)
  let eH := higgsNoiseEmbedding (𝔤 := 𝔤) (V := V)
  let FC' := cylindricalIntervalClosureMap eC FC
  let GH' := cylindricalIntervalClosureMap eH GH
  refine ⟨FC' + GH', ?_, ?_⟩
  · filter_upwards [hJet, ae_inner_sum_projected_integrals I hW F G a] with ω hω h
    exact (congrArg (inner ℝ a) hω).trans h
  · let μ : Measure (ℝ × Torus2) := volume
    change (⇑((FC' : Lp Y 2 μ) + (GH' : Lp Y 2 μ))) =ᵐ[μ] _
    filter_upwards [ae_cylindricalVectorTest_eq_adjoint _ 0 z.1 F a.fst hF,
      ae_cylindricalVectorTest_eq_adjoint _ 0 z.1 G a.snd hG,
      coeFn_cylindricalIntervalClosureMap eC FC, coeFn_cylindricalIntervalClosureMap eH GH,
      Lp.coeFn_add (FC' : Lp Y 2 μ) (GH' : Lp Y 2 μ)] with u hC hH heC heH hadd
    rw [hadd, Pi.add_apply, heC, heH]
    change eC ((FC : Lp Conn 2 μ) u) + eH ((GH : Lp V 2 μ) u) = _
    rw [show (FC : Lp Conn 2 μ) u = _ from hC, show (GH : Lp V 2 μ) u = _ from hH]
    by_cases hu : u ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) z.1
    · simp only [indicator_of_mem hu, adjoint_yEndSum_apply, eC, eH]
    · simp only [indicator_of_notMem hu, map_zero, add_zero]

private theorem iteratedFDerivWithin_joint_band_column
    (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (hI : I.Admissible C₀ ϰ T₀) (m j k : ℕ) (v : Fin k → JetPoint)
    (z : JetPoint) (hz : z ∈ jetSlab I.T) {s : ℝ} (hs : 0 < s) (y : Torus2) (u : Y) :
    iteratedFDerivWithin ℝ k
      (fun p : JetPoint => lagLocalizedCovariantHeatKernel (yKernel I.q I.p) I.ρ χ
        (((2 : ℝ) ^ m)⁻¹) ((2 : ℝ) ^ j) p.1 (torusProj p.2) s y u) (jetSlab I.T) z v =
      yEndSum (cutoffBandKernelJet I.q χ I.ρ I.T m j v z s y)
        (cutoffBandKernelJet I.p χ I.ρ I.T m j v z s y) u := by
  let g := rhoEps I.ρ (((2 : ℝ) ^ m)⁻¹)
  let N := (2 : ℝ) ^ j
  let A (p : JetPoint) := zeroExtendedLagKernel I.q
    (fun v => g v * dyadicCutoffN χ N v) p.1 (torusProj p.2) s y
  let B (p : JetPoint) := zeroExtendedLagKernel I.p
    (fun v => g v * dyadicCutoffN χ N v) p.1 (torusProj p.2) s y
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    hI.2.2.2.1.1.comp (contDiff_const.mul contDiff_id)
  have hA : ContDiffOn ℝ (⊤ : ℕ∞) A (jetSlab I.T) := by
    simpa only [A, zeroExtended_band_eq I.q hχ] using
      liftSmooth_dyadicKernel_smul I.q hI.2.2.2.2.2.2.1.1 hχ hg N hs y
  have hB : ContDiffOn ℝ (⊤ : ℕ∞) B (jetSlab I.T) := by
    simpa only [B, zeroExtended_band_eq I.p hχ] using
      liftSmooth_dyadicKernel_smul I.p hI.2.2.2.2.2.2.2.2.1 hχ hg N hs y
  let AC : (Conn →L[ℝ] Conn) →L[ℝ] Y :=
    (yInl : Conn →L[ℝ] Y).comp (ContinuousLinearMap.apply ℝ Conn u.fst)
  let BH : (V →L[ℝ] V) →L[ℝ] Y :=
    (yInr : V →L[ℝ] Y).comp (ContinuousLinearMap.apply ℝ V u.snd)
  have he (p : JetPoint) :
      lagLocalizedCovariantHeatKernel (yKernel I.q I.p) I.ρ χ
        (((2 : ℝ) ^ m)⁻¹) N p.1 (torusProj p.2) s y u = (AC ∘ A + BH ∘ B) p := by
    change _ = AC (A p) + BH (B p)
    rw [show A p = _ from zeroExtended_band_eq I.q hχ g N p.1 s (torusProj p.2) y,
      show B p = _ from zeroExtended_band_eq I.p hχ g N p.1 s (torusProj p.2) y]
    simp only [lagLocalizedCovariantHeatKernel, dyadicKernel, yKernel, smul_apply, AC, BH,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, yEndSum_apply_split,
      smul_add, map_smul, smul_smul, dyadicCutoffN, g]
  have hQ : UniqueDiffOn ℝ (jetSlab I.T) := (uniqueDiffOn_Ioc _ _).prod uniqueDiffOn_univ
  rw [funext he, iteratedFDerivWithin_add_apply
    ((AC.contDiff.comp_contDiffOn hA z hz).of_le (by simp))
    ((BH.contDiff.comp_contDiffOn hB z hz).of_le (by simp)) hQ hz,
    AC.iteratedFDerivWithin_comp_left ((hA z hz).of_le (by simp)) hQ hz le_rfl,
    BH.iteratedFDerivWithin_comp_left ((hB z hz).of_le (by simp)) hQ hz le_rfl]
  exact (yEndSum_apply_split _ _ u).symm

/-- Internal. The terminal covariant derivative of a regulated joint heat band. -/
@[expose] noncomputable def cutoffLinearWordKernel (I : Inputs S χ Ω) (m j : ℕ)
    (w : List (Option (Fin 2))) (t : ℝ) (x : Torus2) (s : ℝ) (y : Torus2) : Y →L[ℝ] Y :=
  mixedKernelRow (yAct S) I.B
    (fun s y t x => lagLocalizedCovariantHeatKernel (yKernel I.q I.p) I.ρ χ
      (((2 : ℝ) ^ m)⁻¹) ((2 : ℝ) ^ j) t x s y)
    I.T w [] 0 s y t x

private theorem liftSmooth_lagLocalized_yKernel
    (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (hI : I.Admissible C₀ ϰ T₀) (m j : ℕ) {s : ℝ} (hs : 0 < s) (y : Torus2) :
    LiftSmooth I.T (fun t x => lagLocalizedCovariantHeatKernel (yKernel I.q I.p) I.ρ χ
      (((2 : ℝ) ^ m)⁻¹) ((2 : ℝ) ^ j) t x s y) := by
  have hg : ContDiff ℝ (⊤ : ℕ∞) (rhoEps I.ρ (((2 : ℝ) ^ m)⁻¹)) :=
    hI.2.2.2.1.1.comp (contDiff_const.mul contDiff_id)
  simpa only [lagLocalizedCovariantHeatKernel_eq_rhoEps_smul_dyadicKernel] using
    liftSmooth_dyadicKernel_smul (yKernel I.q I.p)
      (isPositiveGapSmooth_yKernel hI.2.2.2.2.2.2.1.1 hI.2.2.2.2.2.2.2.2.1) hχ
      hg ((2 : ℝ) ^ j) hs y

/-- Internal. Each actual covariant terminal word is a joint Wiener integral with
rows given by the adjoints of the covariantly differentiated cutoff kernel. -/
theorem exists_ae_cutoffLinearWord_rows (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (m j : ℕ) (w : List (Option (Fin 2)))
    {t : ℝ} (ht : t ∈ Ioc 0 I.T) (x : Torus2) :
    letI : IsProbabilityMeasure I.P := hI.1
    ∃ F : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y,
      (∀ i, (F i : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (cutoffLinearWordKernel I m j w t x) i 0 t) ∧
      (fun ω => spaceTimeDerivativeWord (yAct S) I.B I.T
        ((I.D ϰ ω m).ansatz.linear j) w t x) =ᵐ[I.P] hI.2.1.cylindricalVectorIntegral F := by
  let : IsProbabilityMeasure I.P := hI.1
  let hW := hI.2.1
  let μ : Measure (ℝ × Torus2) := volume
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let z : JetPoint := (t, ξ)
  have hz : z ∈ jetSlab I.T := ⟨ht, mem_univ _⟩
  have hB : LiftSmooth I.T I.B := hI.2.2.2.2.1.1.2.1.1
  obtain ⟨ι, hι, k, v, C, _, hCoeff⟩ :=
    exists_spaceTimeDerivativeWord_jetExpansion (yAct S) hB w
  let := hι
  let K := cutoffLinearWordKernel I m j w t (torusProj ξ)
  let K₀ (s : ℝ) (y : Torus2) (r : ℝ) (x : Torus2) :=
    lagLocalizedCovariantHeatKernel (yKernel I.q I.p) I.ρ χ
      (((2 : ℝ) ^ m)⁻¹) ((2 : ℝ) ^ j) r x s y
  let Q (i : ι) (s : ℝ) (y : Torus2) :=
    yEndSum (cutoffBandKernelJet I.q χ I.ρ I.T m j (v i) z s y)
      (cutoffBandKernelJet I.p χ I.ρ I.T m j (v i) z s y)
  have hKernel {s : ℝ} (hs : 0 < s) (y : Torus2) (a : Y) :
      K s y a = ∑ i, C i z (Q i s y a) := by
    have hP : LiftSmooth I.T (K₀ s y) := liftSmooth_lagLocalized_yKernel I hχ hI m j hs y
    have hPa : LiftSmooth I.T (fun r x => K₀ s y r x a) := by
      let L := ContinuousLinearMap.apply ℝ Y a
      change ContDiffOn ℝ (⊤ : ℕ∞) (L ∘ fun v : JetPoint => K₀ s y v.1 (torusProj v.2))
        (jetSlab I.T)
      exact L.contDiff.comp_contDiffOn hP
    change spaceTimeDerivativeWord (kernelTerminalAction (yAct S)) I.B I.T (K₀ s y) w
      z.1 (torusProj z.2) a = _
    rw [spaceTimeDerivativeWord_operator_apply (yAct S) hB hP a w z hz,
      hCoeff (fun r x => K₀ s y r x a) hPa z hz]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (C i z)
      (iteratedFDerivWithin_joint_band_column I hχ hI m j (k i) (v i) z hz hs y a)
  obtain ⟨_, _, hSamples⟩ := ae_cutoffLinearRealizations I hχ hT₀ hκ hκ₁ hI
  let U (ω : Ω) :=
    spaceTimeDerivativeWord (yAct S) I.B I.T ((I.D ϰ ω m).ansatz.linear j) w t (torusProj ξ)
  let e := stdOrthonormalBasis ℝ Y
  have hRow (b : Fin (Module.finrank ℝ Y)) :
      ∃ F : cylindricalIntervalClosure Y,
        (F : Lp Y 2 μ) =ᵐ[μ] cylindricalKernelRowOn K b 0 t ∧
        (fun ω => inner ℝ (e b) (U ω)) =ᵐ[I.P] hW.cylindricalIntegration F := by
    let a (i : ι) := (C i z).adjoint (e b)
    choose H hH hRep using fun i =>
      exists_cutoffLinearJet_test_windowedAdjoint I hχ hT₀ hκ₁ hI m j (k i) (v i) z hz (a i)
    refine ⟨∑ i, H i, ?_, ?_⟩
    · have hSum : ((∑ i, H i : cylindricalIntervalClosure Y) : Lp Y 2 μ) =
          ∑ i, (H i : Lp Y 2 μ) := map_sum (cylindricalIntervalClosure Y).subtype _ _
      rw [hSum]
      filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => (H i : Lp Y 2 μ)),
        ae_all_iff.2 hRep] with u hu hRep'
      rw [hu, cylindricalKernelRowOn]
      by_cases hs : u ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) t
      · simp_rw [hRep', indicator_of_mem hs, cylindricalKernelRow_eq_adjoint]
        apply ext_inner_right ℝ
        intro v'
        rw [sum_inner, ContinuousLinearMap.adjoint_inner_left, hKernel hs.1 u.2 v', inner_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [indicator_of_mem (show u ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) z.1 from hs)]
        exact (ContinuousLinearMap.adjoint_inner_left (Q i u.1 u.2) v' (a i)).trans
          (ContinuousLinearMap.adjoint_inner_left (C i z) (Q i u.1 u.2 v') (e b))
      · rw [indicator_of_notMem hs]
        exact Finset.sum_eq_zero fun i _ => (hRep' i).trans (indicator_of_notMem hs _)
    · rw [map_sum]
      filter_upwards [hSamples, ae_all_iff.2 hH,
        Lp.coeFn_fun_finsetSum Finset.univ (fun i => hW.cylindricalIntegration (H i))]
        with ω hω hH' hSum
      rw [hSum, show U ω = ∑ i, C i z (cutoffLinearJet I ϰ m j (v i) ω z) from
        hCoeff _ (hω m j).1 z hz, inner_sum]
      exact Finset.sum_congr rfl fun i _ =>
        (ContinuousLinearMap.adjoint_inner_left _ _ _).symm.trans (hH' i)
  choose F hF hF' using hRow
  refine ⟨F, hF, ?_⟩
  filter_upwards [ae_all_iff.2 hF'] with ω hω
  exact InnerProductSpace.ext_inner_left_basis e.toBasis fun i =>
    (hω i).trans (hW.inner_basis_cylindricalVectorIntegral F i ω).symm

private theorem cutoffLinearWordKernel_eq_zero_off_lag
    (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (hI : I.Admissible C₀ ϰ T₀) (m j : ℕ) (w : List (Option (Fin 2)))
    {s t : ℝ} (hs : 0 < s) (ht : t ∈ Ioc 0 I.T) (x y : Torus2)
    (hlag : ((2 : ℝ) ^ j) ^ 2 * (t - s) ∉ Icc (1 / 16 : ℝ) 16) :
    cutoffLinearWordKernel I m j w t x s y = 0 := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let z : JetPoint := (t, ξ)
  have hz : z ∈ jetSlab I.T := ⟨ht, mem_univ _⟩
  let K (r : ℝ) (x : Torus2) := lagLocalizedCovariantHeatKernel (yKernel I.q I.p) I.ρ χ
    (((2 : ℝ) ^ m)⁻¹) ((2 : ℝ) ^ j) r x s y
  let L (v : JetPoint) := ((2 : ℝ) ^ j) ^ 2 * (v.1 - s)
  have hL : Continuous L := continuous_const.mul (continuous_fst.sub continuous_const)
  let U := L ⁻¹' (Icc (1 / 16 : ℝ) 16)ᶜ
  have hU : IsOpen U := isClosed_Icc.isOpen_compl.preimage hL
  have he : (fun v : JetPoint => K v.1 (torusProj v.2)) =ᶠ[𝓝[jetSlab I.T] z] 0 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hlag)] with v hv
    exact lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem _ hχ.2.2.1 _ _ _ _ _ _ _ hv
  have hB : LiftSmooth I.T I.B := hI.2.2.2.2.1.1.2.1.1
  obtain ⟨ι, hι, k, v, C, _, hEq⟩ :=
    exists_spaceTimeDerivativeWord_jetExpansion (kernelTerminalAction (yAct S)) hB w
  let := hι
  change spaceTimeDerivativeWord (kernelTerminalAction (yAct S)) I.B I.T K w t (torusProj ξ) = 0
  rw [hEq K (liftSmooth_lagLocalized_yKernel I hχ hI m j hs y) z hz]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [he.iteratedFDerivWithin_eq (he.eq_of_nhdsWithin hz) (k i)]
  simp only [iteratedFDerivWithin_zero, Pi.zero_apply, zero_apply, map_zero]

private theorem mixedRowLoss_terminal_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → Conn) (T C₀ ϰ : ℝ) {k : ℕ} (hk : k ≤ 13) {C A : ℝ} (hCA : C ≤ A) :
    mixedRowLoss S B T C₀ C k 0 0 ≤ ENNReal.ofReal A * lossFactor S C₀ ϰ T B := by
  let F := fun t => curvature S (B t)
  let Q (i : ℕ) := 1 + curvNorm S B F 0 T i
  have hQ : Q k ≤ Q 100 := add_le_add le_rfl (curvNorm_mono_k S B F 0 T (by omega))
  have hpow (δ : ℝ≥0∞) : Q k ^ (k + 2) ≤ (Q 100 + δ) ^ (100 : ℕ) :=
    (pow_le_pow_left' hQ _).trans
      ((pow_le_pow_right' (show 1 ≤ Q 100 from le_self_add) (by omega)).trans
        (pow_le_pow_left' le_self_add _))
  unfold mixedRowLoss lossFactor
  rw [mul_assoc]
  simpa only [mul_zero, Nat.add_zero, Nat.max_zero] using
    mul_le_mul' (ENNReal.ofReal_le_ofReal hCA) (mul_le_mul' le_rfl (hpow _))

/-- Internal. The regulated covariant kernel words through order thirteen have
a uniform lag-localized Gaussian majorant with the admissible loss. -/
theorem eventually_exists_cutoffLinearWordKernel_bound (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ A c : ℝ, 0 < A ∧ 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω) {ϰ T₀ : ℝ},
        T₀ ≤ 1 / 128 → I.Admissible C₀ ϰ T₀ →
        ∀ (m j : ℕ) (w : List (Option (Fin 2))), parabolicOrder w ≤ 13 →
        ∀ {s t : ℝ}, 0 < s → t ∈ Ioc 0 I.T → ∀ x y,
          let N := (2 : ℝ) ^ j
          ‖cutoffLinearWordKernel I m j w t x s y‖ ≤
            A * I.T ^ (-deltaLossOf ϰ) * N ^ (parabolicOrder w + 2) *
              (Icc (1 / 16 : ℝ) 16).indicator
                (fun _ => Real.exp (-(c * N ^ 2 * dist x y ^ 2))) (N ^ 2 * (t - s)) := by
  classical
  filter_upwards [curvedKernel_mixedBareRows S] with C₀ hRows
  obtain ⟨c, hc, hRaw⟩ := hRows
  obtain ⟨ρ₀, hρ₀⟩ := mollifierClass_nonempty
  choose B hB hloc using fun k : Fin 14 => localized_mixedKernelRows_le_of_bareRows
    S (yAct S) _ (fun {T B K} h => by
      obtain ⟨q, p, hq, hp, rfl⟩ := h
      exact isPositiveGapSmooth_yKernel hq.1 hp.1) hRaw k 0 0 (by decide) hχ hρ₀
  choose R hR hReg using fun l : Fin 7 => exists_iteratedDeriv_rhoEps_le_on_lag_window l ρ₀ hρ₀
  let B₁ := 1 + ∑ k, B k
  let R₁ := 1 + ∑ l, R l
  let C₁ := 1 + ∑ k : Fin 14, ((spaceTimeWords (k : ℕ)).length : ℝ)
  have hB₁ : 0 < B₁ := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun k _ => (hB k).le)
  have hR₁ : 0 < R₁ := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun l _ => (hR l).le)
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hBC (k : Fin 14) : B k ≤ B₁ :=
    (Finset.single_le_sum (fun l _ => (hB l).le) (Finset.mem_univ k)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hRC (l : Fin 7) : R l ≤ R₁ :=
    (Finset.single_le_sum (fun h _ => (hR h).le) (Finset.mem_univ l)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hLen (k : ℕ) (hk : k ≤ 13) : ((spaceTimeWords k).length : ℝ) ≤ C₁ :=
    (Finset.single_le_sum (f := fun k : Fin 14 => ((spaceTimeWords (k : ℕ)).length : ℝ))
      (fun _ _ => by positivity) (Finset.mem_univ ⟨k, by omega⟩)).trans
      (le_add_of_nonneg_left zero_le_one)
  let A := (2 : ℝ) ^ (13 : ℕ) * 7 * R₁ * C₁ * B₁
  refine ⟨A, c, by dsimp [A]; positivity, hc, ?_⟩
  intro Ω _ I ϰ T₀ hT₀ hI m j w hw s t hs ht x y N
  let q := parabolicOrder w
  let G := I.T ^ (-deltaLossOf ϰ)
  let e := Real.exp (-(c * N ^ 2 * dist x y ^ 2))
  let K := yKernel I.q I.p
  let ε := ((2 : ℝ) ^ m)⁻¹
  let a := rhoEps I.ρ ε
  let L (r : ℝ) (x : Torus2) := dyadicKernel K χ N r x s y
  let b (r : ℝ) := a (r - s)
  have hN : 0 < N := by dsimp [N]; positivity
  have hT : 0 < I.T := hI.2.2.1.1
  have hT' : I.T ≤ 1 / 128 := hI.2.2.1.2.trans hT₀
  have hG : 0 ≤ G := Real.rpow_nonneg hT.le _
  have he : 0 ≤ e := Real.exp_nonneg _
  by_cases hlag : N ^ 2 * (t - s) ∈ Icc (1 / 16 : ℝ) 16
  · rw [indicator_of_mem hlag]
    have hlow : (64 : ℝ)⁻¹ * (N ^ 2)⁻¹ ≤ t - s := by
      rw [← one_div, ← div_eq_mul_inv, div_div]
      apply (div_le_iff₀ (by positivity)).2
      nlinarith only [hlag.1]
    have hupp : t - s ≤ 64 * (N ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv]
      apply (le_div_iff₀ (by positivity)).2
      linarith only [show (t - s) * N ^ 2 ≤ 16 from (mul_comm _ _).trans_le hlag.2]
    have hst : s < t := sub_pos.1 ((by positivity : 0 < (64 : ℝ)⁻¹ * (N ^ 2)⁻¹).trans_le hlow)
    have hFlow := hI.2.2.2.2.1.1.2.1
    have hIker : ∃ q p, IsCovHeatKernelCurv S S.bracket I.T I.B q ∧
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) I.T I.B p ∧ K = yKernel q p :=
      ⟨I.q, I.p, hI.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2, rfl⟩
    have hL : LiftSmooth I.T L := by
      simpa only [one_smul] using liftSmooth_dyadicKernel_smul K
        (isPositiveGapSmooth_yKernel hI.2.2.2.2.2.2.1.1 hI.2.2.2.2.2.2.2.2.1) hχ
        (g := fun _ => 1) contDiff_const N hs y
    have ha : ContDiff ℝ (⊤ : ℕ∞) a := hI.2.2.2.1.1.comp (contDiff_const.mul contDiff_id)
    have hb : ContDiff ℝ (⊤ : ℕ∞) b := ha.comp (contDiff_id.sub contDiff_const)
    have hUnreg (v : List (Option (Fin 2))) (hv : parabolicOrder v ≤ 13) :
        ‖spaceTimeDerivativeWord (kernelTerminalAction (yAct S)) I.B I.T L v t x‖ ≤
          B₁ * G * N ^ (parabolicOrder v + 2) * e := by
      let k : Fin 14 := ⟨parabolicOrder v, by omega⟩
      have h := (hloc k hT hT' hFlow hIker hN hs hst ht.2 hlow hupp v [] rfl rfl y x).2.1
      have hΛ := (mixedRowLoss_terminal_le S I.B I.T C₀ ϰ hv (hBC k)).trans
        (mul_le_mul' le_rfl hI.2.2.2.2.2.1)
      have h₁ := h.trans (mul_le_mul' hΛ le_rfl)
      apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
      rw [ofReal_norm, mul_assoc (B₁ * G), ENNReal.ofReal_mul (show 0 ≤ B₁ * G by positivity),
        ENNReal.ofReal_mul hB₁.le]
      simpa only [mixedKernelRow, List.replicate_zero, List.map_nil, List.nil_append,
        spaceTimeDerivativeWord, mixedRowScale, ↓reduceIte, Nat.cast_zero, neg_zero, zero_div,
        Real.rpow_zero, one_mul, G, e, k, L, mul_assoc] using h₁
    have hCut (l : ℕ) (hl : l ≤ 6) : |iteratedDeriv l b t| ≤ R₁ * (N ^ 2) ^ l := by
      let i : Fin 7 := ⟨l, by omega⟩
      have h low := hReg i I.ρ hI.2.2.2.1 (Or.inl (by dsimp [i]; omega))
        (ε := ε) (N := N) (τ := t - s) (by dsimp [ε]; positivity) hN low
      have hl' : 1 / (64 * N ^ 2) ≤ t - s := by
        convert hlow using 1
        rw [one_div, mul_inv]
      rw [show iteratedDeriv l b t = iteratedDeriv l a (t - s) from
        congrFun (iteratedDeriv_comp_sub_const l a s) t]
      exact (h hl').trans (mul_le_mul_of_nonneg_right (hRC i) (by positivity))
    have hRegWord := norm_spaceTimeDerivativeWord_smul_le (kernelTerminalAction (yAct S))
      hFlow.1 hL hb w ht x
    have hK : cutoffLinearWordKernel I m j w t x s y =
        spaceTimeDerivativeWord (kernelTerminalAction (yAct S)) I.B I.T
          (fun r x => b r • L r x) w t x := by
      simp only [cutoffLinearWordKernel, mixedKernelRow, List.replicate_zero, List.map_nil,
        List.nil_append, spaceTimeDerivativeWord,
        lagLocalizedCovariantHeatKernel_eq_rhoEps_smul_dyadicKernel,
        L, b, a, ε, K, N]
    rw [hK]
    refine hRegWord.trans ?_
    have hterm (l : ℕ) (hl : l ∈ Finset.range (q / 2 + 1)) :
        |iteratedDeriv l b t| *
          ((spaceTimeWords (q - 2 * l)).map fun v =>
            ‖spaceTimeDerivativeWord (kernelTerminalAction (yAct S)) I.B I.T L v t x‖).sum ≤
          R₁ * C₁ * B₁ * G * N ^ (q + 2) * e := by
      have hl' := Finset.mem_range.mp hl
      have hsum : ((spaceTimeWords (q - 2 * l)).map fun v =>
            ‖spaceTimeDerivativeWord (kernelTerminalAction (yAct S)) I.B I.T L v t x‖).sum ≤
          C₁ * (B₁ * G * N ^ (q - 2 * l + 2) * e) := by
        calc
          _ ≤ ((spaceTimeWords (q - 2 * l)).map fun _ =>
            B₁ * G * N ^ (q - 2 * l + 2) * e).sum :=
              List.sum_le_sum fun v hv => by
                have hv' := (mem_spaceTimeWords_iff _ _).mp hv
                exact (hUnreg v (by omega)).trans_eq (by rw [hv'])
          _ = ((spaceTimeWords (q - 2 * l)).length : ℝ) *
                (B₁ * G * N ^ (q - 2 * l + 2) * e) := by simp [nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (hLen _ (by omega)) (by positivity)
      refine (mul_le_mul (hCut l (by omega)) hsum (List.sum_nonneg (by simp))
        (by positivity)).trans_eq ?_
      rw [← pow_mul, show q + 2 = 2 * l + (q - 2 * l + 2) by omega, pow_add]
      ring
    have hwordlen : ∀ v : List (Option (Fin 2)), v.length ≤ parabolicOrder v := by
      intro v
      induction v with
      | nil => rfl
      | cons a l ih =>
        cases a <;> simp only [List.length_cons, parabolicOrder_cons, Option.elim_none,
          Option.elim_some] <;> omega
    let D := R₁ * C₁ * B₁ * G * N ^ (q + 2) * e
    change (2 : ℝ) ^ w.length * (∑ l ∈ Finset.range (q / 2 + 1), _) ≤ _
    calc
      _ ≤ (2 : ℝ) ^ (13 : ℕ) * (∑ _ ∈ Finset.range (q / 2 + 1), D) := by
        refine mul_le_mul (pow_le_pow_right₀ (by norm_num) ((hwordlen w).trans hw))
          (Finset.sum_le_sum hterm) (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _)
            (List.sum_nonneg (by simp))) (by positivity)
      _ ≤ (2 : ℝ) ^ (13 : ℕ) * (7 * D) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        gcongr
        exact_mod_cast (show q / 2 + 1 ≤ 7 by omega)
      _ = A * G * N ^ (q + 2) * e := by dsimp [A, D]; ring
  · rw [indicator_of_notMem hlag, mul_zero,
      cutoffLinearWordKernel_eq_zero_off_lag I hχ hI m j w hs ht x y hlag]
    exact (norm_zero (E := Y →L[ℝ] Y)).le

private theorem continuous_cutoffLinearWordKernel_row
    (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (hI : I.Admissible C₀ ϰ T₀) (m j : ℕ) (w : List (Option (Fin 2))) (x : Torus2)
    (i : Fin (Module.finrank ℝ Y)) (u : ℝ × Torus2) :
    Continuous (fun t : Icc (0 : ℝ) I.T =>
      cylindricalKernelRowOn (cutoffLinearWordKernel I m j w t x) i 0 t u) := by
  let J (t : Icc (0 : ℝ) I.T) := cutoffLinearWordKernel I m j w t x
  let f (t : Icc (0 : ℝ) I.T) := cylindricalKernelRowOn (J t) i 0 t u
  by_cases hs : 0 < u.1
  · let N := (2 : ℝ) ^ j
    let δ := (N ^ 2)⁻¹ / 32
    have hN : 0 < N := by dsimp [N]; positivity
    have hδ : 0 < δ := by dsimp [δ]; positivity
    let A : Set (Icc (0 : ℝ) I.T) := Subtype.val ⁻¹' Ioi u.1
    let D : Set (Icc (0 : ℝ) I.T) := Subtype.val ⁻¹' Iio (u.1 + δ)
    have hA : IsOpen A := isOpen_Ioi.preimage continuous_subtype_val
    have hD : IsOpen D := isOpen_Iio.preimage continuous_subtype_val
    have hCover : A ∪ D = univ := by
      apply eq_univ_of_forall
      intro t
      by_cases ht : u.1 < (t : ℝ)
      · exact Or.inl ht
      · exact Or.inr ((le_of_not_gt ht).trans_lt (lt_add_of_pos_right _ hδ))
    have hCont : ContinuousOn (fun t : Icc (0 : ℝ) I.T => J t u.1 u.2) A := by
      obtain ⟨ξ, rfl⟩ := torusProj_surjective x
      have hB : LiftSmooth I.T I.B := hI.2.2.2.2.1.1.2.1.1
      let P (t : ℝ) (x : Torus2) := lagLocalizedCovariantHeatKernel (yKernel I.q I.p) I.ρ χ
        (((2 : ℝ) ^ m)⁻¹) ((2 : ℝ) ^ j) t x u.1 u.2
      have hP : LiftSmooth I.T P := liftSmooth_lagLocalized_yKernel I hχ hI m j hs u.2
      have hw := (contDiffOn_spaceTimeDerivativeWord (kernelTerminalAction (yAct S))
        (φ := P) hB hP w).continuousOn
      exact hw.comp (continuous_subtype_val.prodMk (continuous_const (y := ξ))).continuousOn
        (fun t ht => ⟨⟨hs.trans ht, t.2.2⟩, mem_univ _⟩)
    have h₁ : ContinuousOn f A := by
      let L := ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Y) (F := Y)
      refine ((L.continuous.comp_continuousOn hCont).clm_apply
        (continuousOn_const (c := stdOrthonormalBasis ℝ Y i))).congr ?_
      intro t ht
      have hm : u ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ) := ⟨hs, le_of_lt ht⟩
      simp only [f, cylindricalKernelRowOn, indicator_of_mem hm, cylindricalKernelRow_eq_adjoint]
      rfl
    have h₂ : ContinuousOn f D := by
      refine (continuousOn_const (c := (0 : Y))).congr ?_
      intro t ht
      by_cases hm : u ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)
      · have hlag : N ^ 2 * ((t : ℝ) - u.1) < 1 / 16 := by
          have hd : N ^ 2 * δ = 1 / 32 := by
            dsimp only [δ]
            rw [← mul_div_assoc, mul_inv_cancel₀ (pow_pos hN 2).ne']
          have ht' : (t : ℝ) - u.1 < δ := by
            have hh : (t : ℝ) < u.1 + δ := ht
            linarith
          exact (mul_lt_mul_of_pos_left ht' (pow_pos hN 2)).trans (by rw [hd]; norm_num)
        have hz := cutoffLinearWordKernel_eq_zero_off_lag I hχ hI m j w hs
          (show (t : ℝ) ∈ Ioc 0 I.T from ⟨hs.trans_le hm.2, t.2.2⟩) x u.2
          (fun h => (not_le_of_gt hlag) h.1)
        simp only [f, cylindricalKernelRowOn, indicator_of_mem hm, cylindricalKernelRow_eq_adjoint,
          J, hz, map_zero, zero_apply]
      · exact indicator_of_notMem hm _
    exact continuousOn_univ.mp (hCover ▸ h₁.union_of_isOpen h₂ hA hD)
  · have hf : f = fun _ => 0 := funext fun t =>
      indicator_of_notMem (show u ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ) from
        fun h => hs h.1) _
    change Continuous f
    rw [hf]
    exact continuous_const

/-- Internal. The actual covariant word has a continuous family of closed Wiener
rows in terminal time with a uniform squared norm and the dyadic lag support. -/
theorem eventually_exists_cutoffLinearWord_rows_bound (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ C > (0 : ℝ),
      ∀ {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω) {ϰ T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → (hI : I.Admissible C₀ ϰ T₀) →
        ∀ (m j : ℕ) (w : List (Option (Fin 2))), parabolicOrder w ≤ 13 → ∀ x : Torus2,
          letI : IsProbabilityMeasure I.P := hI.1
          let N := (2 : ℝ) ^ j
          let M := C * (I.T ^ (-deltaLossOf ϰ) * N ^ parabolicOrder w) ^ 2
          ∃ F : ℝ → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y,
            (∀ i, ContinuousOn (fun t => F t i) (Icc 0 I.T)) ∧
            (∀ t ∈ Icc 0 I.T, ∀ i, ‖F t i‖ ^ 2 ≤ M) ∧
            (∀ t ∈ Icc 0 I.T, ∀ i, ∀ᵐ u ∂(volume : Measure (ℝ × Torus2)),
              t - u.1 ∉ Icc 0 (16 * (N ^ 2)⁻¹) → (F t i : Lp Y 2 volume) u = 0) ∧
            ∀ t ∈ Ioc 0 I.T, (fun ω => spaceTimeDerivativeWord (yAct S) I.B I.T
              ((I.D ϰ ω m).ansatz.linear j) w t x) =ᵐ[I.P]
                hI.2.1.cylindricalVectorIntegral (F t) := by
  classical
  filter_upwards [eventually_exists_cutoffLinearWordKernel_bound S hχ] with C₀ hK
  obtain ⟨A, c, hA, hc, hK⟩ := hK
  let C := 16 * Real.pi / c * A ^ 2
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro Ω _ I ϰ T₀ hT₀ hκ hκ₁ hI m j w hw x N M
  let : IsProbabilityMeasure I.P := hI.1
  let μ : Measure (ℝ × Torus2) := volume
  let D := Icc (0 : ℝ) I.T
  let J (t : D) := cutoffLinearWordKernel I m j w t x
  let U (t : ℝ) (ω : Ω) := spaceTimeDerivativeWord (yAct S) I.B I.T
    ((I.D ϰ ω m).ansatz.linear j) w t x
  have hN : 0 < N := by dsimp [N]; positivity
  have hT : 0 < I.T := hI.2.2.1.1
  have hRows (t : D) : ∃ F : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y,
      (∀ i, (F i : Lp Y 2 μ) =ᵐ[μ] cylindricalKernelRowOn (J t) i 0 t) ∧
      (0 < (t : ℝ) → U t =ᵐ[I.P] hI.2.1.cylindricalVectorIntegral F) := by
    by_cases ht : 0 < (t : ℝ)
    · obtain ⟨F, hF, he⟩ := exists_ae_cutoffLinearWord_rows I hχ hT₀ hκ hκ₁ hI m j w
        ⟨ht, t.2.2⟩ x
      exact ⟨F, hF, fun _ => he⟩
    · have hz : (t : ℝ) = 0 := le_antisymm (le_of_not_gt ht) t.2.1
      refine ⟨fun _ => 0, fun i => ?_, fun hh => (ht hh).elim⟩
      simpa only [Submodule.coe_zero, cylindricalKernelRowOn, hz, Ioc_self,
        preimage_empty, indicator_empty, Pi.zero_def] using
        (Lp.coeFn_zero (E := Y) (p := 2) (μ := μ))
  choose F hF hMatch using hRows
  let L := A * (I.T ^ (-deltaLossOf ϰ) * N ^ parabolicOrder w)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hEnv (t : D) (s : ℝ) (hs : s ∈ Ioc 0 (t : ℝ)) (y : Torus2) :
      ‖J t s y‖ ≤ L * N ^ 2 * (Icc (1 / 16 : ℝ) 16).indicator
        (fun _ => Real.exp (-(c * N ^ 2 * dist x y ^ 2))) (N ^ 2 * ((t : ℝ) - s)) := by
    have h := hK I hT₀ hI m j w hw hs.1 ⟨hs.1.trans_le hs.2, t.2.2⟩ x y
    refine h.trans_eq ?_
    dsimp only [L]
    rw [pow_add]
    ring
  have hSq (t : D) (i : Fin (Module.finrank ℝ Y)) : ‖F t i‖ ^ 2 ≤ M := by
    refine (norm_sq_of_ae_lagGaussian_row hN hc (hEnv t) (hF t i)).trans_eq ?_
    dsimp only [M, C, L]
    ring
  let B : ℝ≥0 := ⟨L * N ^ 2, by positivity⟩
  have hDom (t : D) (s : ℝ) (hs : s ∈ Ioc 0 (t : ℝ)) (y : Torus2) :
      ‖J t s y‖ ≤ (B : ℝ) := by
    refine (hEnv t s hs y).trans ?_
    apply mul_le_of_le_one_right (by positivity)
    by_cases hh : N ^ 2 * ((t : ℝ) - s) ∈ Icc (1 / 16 : ℝ) 16
    · rw [indicator_of_mem hh]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    · rw [indicator_of_notMem hh]
      exact zero_le_one
  have hCont (i : Fin (Module.finrank ℝ Y)) : Continuous (fun t : D => F t i) :=
    continuous_closedRows_of_dominated_lagLocalized (K := J)
      (fun t => F t i) (fun t => hF t i) B hDom
      (continuous_cutoffLinearWordKernel_row I hχ hI m j w x i)
  let f := projIcc (0 : ℝ) I.T hT.le
  have hf (t : ℝ) (ht : t ∈ D) : f t = ⟨t, ht⟩ := by
    apply Subtype.ext
    change ↑(projIcc (0 : ℝ) I.T hT.le t) = t
    rw [coe_projIcc, min_eq_right ht.2, max_eq_right ht.1]
  refine ⟨fun t i => F (f t) i, fun i => ((hCont i).comp continuous_projIcc).continuousOn,
    fun t ht i => by dsimp only; rw [hf t ht]; exact hSq _ _, ?_, ?_⟩
  · intro t ht i
    dsimp only
    rw [hf t ht]
    filter_upwards [hF ⟨t, ht⟩ i] with u hu hOut
    rw [hu, cylindricalKernelRowOn]
    by_cases hWin : u ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) t
    · have hLag : N ^ 2 * (t - u.1) ∉ Icc (1 / 16 : ℝ) 16 := by
        intro h
        apply hOut
        refine ⟨sub_nonneg.mpr hWin.2, ?_⟩
        rw [← div_eq_mul_inv]
        exact (le_div_iff₀ (pow_pos hN 2)).2 ((mul_comm _ _).trans_le h.2)
      have hz := cutoffLinearWordKernel_eq_zero_off_lag I hχ hI m j w hWin.1
        ⟨hWin.1.trans_le hWin.2, ht.2⟩ x u.2 hLag
      simp only [indicator_of_mem hWin, cylindricalKernelRow_eq_adjoint, J, hz,
        map_zero, zero_apply]
    · exact indicator_of_notMem hWin _
  · intro t ht
    change U t =ᵐ[I.P] hI.2.1.cylindricalVectorIntegral (F (f t))
    rw [hf t ⟨ht.1.le, ht.2⟩]
    exact hMatch ⟨t, ⟨ht.1.le, ht.2⟩⟩ ht.1

private theorem cylindricalVectorTest_yEndSum
    (A : ℝ → Torus2 → Conn →L[ℝ] Conn) (B : ℝ → Torus2 → V →L[ℝ] V) (t : ℝ)
    (F : Fin (Module.finrank ℝ Conn) → cylindricalIntervalClosure Conn)
    (G : Fin (Module.finrank ℝ V) → cylindricalIntervalClosure V)
    (J : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    (hF : ∀ i, (F i : Lp Conn 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn A i 0 t)
    (hG : ∀ i, (G i : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn B i 0 t)
    (hJ : ∀ i, (J i : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (fun s y => yEndSum (A s y) (B s y)) i 0 t) (a : Y) :
    cylindricalVectorTest J (innerSL ℝ a) =
      cylindricalIntervalClosureMap (connectionNoiseEmbedding (V := V))
        (cylindricalVectorTest F (innerSL ℝ a.fst)) +
      cylindricalIntervalClosureMap (higgsNoiseEmbedding (𝔤 := 𝔤))
        (cylindricalVectorTest G (innerSL ℝ a.snd)) := by
  let μ : Measure (ℝ × Torus2) := volume
  let FC := cylindricalVectorTest F (innerSL ℝ a.fst)
  let GH := cylindricalVectorTest G (innerSL ℝ a.snd)
  let eC := connectionNoiseEmbedding (𝔤 := 𝔤) (V := V)
  let eH := higgsNoiseEmbedding (𝔤 := 𝔤) (V := V)
  let FC' := cylindricalIntervalClosureMap eC FC
  let GH' := cylindricalIntervalClosureMap eH GH
  apply Subtype.ext
  change (cylindricalVectorTest J (innerSL ℝ a) : Lp Y 2 μ) =
    (FC' : Lp Y 2 μ) + (GH' : Lp Y 2 μ)
  apply Lp.ext
  filter_upwards [ae_cylindricalVectorTest_eq_adjoint A 0 t F a.fst hF,
    ae_cylindricalVectorTest_eq_adjoint B 0 t G a.snd hG,
    ae_cylindricalVectorTest_eq_adjoint _ 0 t J a hJ,
    coeFn_cylindricalIntervalClosureMap eC FC, coeFn_cylindricalIntervalClosureMap eH GH,
    Lp.coeFn_add (FC' : Lp Y 2 μ) (GH' : Lp Y 2 μ)] with z hC hH hJ' heC heH hadd
  rw [hJ', hadd, Pi.add_apply, heC, heH]
  change (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator _ z =
    eC ((cylindricalVectorTest F (innerSL ℝ a.fst) : Lp Conn 2 μ) z) +
      eH ((cylindricalVectorTest G (innerSL ℝ a.snd) : Lp V 2 μ) z)
  rw [hC, hH]
  by_cases hz : z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) t
  · simp only [indicator_of_mem hz, adjoint_yEndSum_apply, eC, eH]
  · simp only [indicator_of_notMem hz, map_zero, add_zero]

private theorem ae_cutoffLinear_eq_joint_integral
    (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (m j : ℕ)
    {t : ℝ} (ht : t ∈ Ioc 0 I.T) (x : Torus2) :
    letI : IsProbabilityMeasure I.P := hI.1
    ∀ J : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y,
      (∀ i, (J i : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn
          (lagLocalizedCovariantHeatKernel (yKernel I.q I.p) I.ρ χ
            (((2 : ℝ) ^ m)⁻¹) ((2 : ℝ) ^ j) t x) i 0 t) →
      (fun ω => (I.D ϰ ω m).ansatz.linear j t x) =ᵐ[I.P]
        hI.2.1.cylindricalVectorIntegral J := by
  let : IsProbabilityMeasure I.P := hI.1
  intro J hJ
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let v : Fin 0 → ℝ × (Fin 2 → ℝ) := Fin.elim0
  obtain ⟨F, G, hF, hG, hEq⟩ :=
    exists_ae_cutoffLinearJet_rows I hχ hT₀ hκ₁ hI m j 0 v (t, ξ) ht
  let A := lagLocalizedCovariantHeatKernel I.q I.ρ χ
    (((2 : ℝ) ^ m)⁻¹) ((2 : ℝ) ^ j) t (torusProj ξ)
  let B := lagLocalizedCovariantHeatKernel I.p I.ρ χ
    (((2 : ℝ) ^ m)⁻¹) ((2 : ℝ) ^ j) t (torusProj ξ)
  have heA : cutoffBandKernelJet I.q χ I.ρ I.T m j v (t, ξ) = A :=
    funext fun s => funext fun y => cutoffBandKernelJet_zero_eq I.q hχ I.ρ I.T m j v (t, ξ) s y
  have heB : cutoffBandKernelJet I.p χ I.ρ I.T m j v (t, ξ) = B :=
    funext fun s => funext fun y => cutoffBandKernelJet_zero_eq I.p hχ I.ρ I.T m j v (t, ξ) s y
  have hF' (l : Fin (Module.finrank ℝ Conn)) :
      (F l : Lp Conn 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn A l 0 t := by
    rw [← heA]
    exact hF l
  have hG' (l : Fin (Module.finrank ℝ V)) :
      (G l : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn B l 0 t := by
    rw [← heB]
    exact hG l
  have hK :
      lagLocalizedCovariantHeatKernel (yKernel I.q I.p) I.ρ χ
        (((2 : ℝ) ^ m)⁻¹) ((2 : ℝ) ^ j) t (torusProj ξ) =
          fun s y => yEndSum (A s y) (B s y) := rfl
  have hJ' (i : Fin (Module.finrank ℝ Y)) :
      (J i : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (fun s y => yEndSum (A s y) (B s y)) i 0 t := by
    rw [← hK]
    exact hJ i
  let hW := hI.2.1
  let e := stdOrthonormalBasis ℝ Y
  have hCoord (i : Fin (Module.finrank ℝ Y)) :
      (fun ω => inner ℝ (e i) ((I.D ϰ ω m).ansatz.linear j t (torusProj ξ))) =ᵐ[I.P]
        fun ω => inner ℝ (e i) (hW.cylindricalVectorIntegral J ω) := by
    have hTest := hW.ae_apply_cylindricalVectorIntegral J (innerSL ℝ (e i))
    rw [cylindricalVectorTest_yEndSum A B t F G J hF' hG' hJ'] at hTest
    filter_upwards [hEq, ae_inner_sum_projected_integrals I hW F G (e i), hTest]
      with ω hω hProjected hJoint
    have hValue : (I.D ϰ ω m).ansatz.linear j t (torusProj ξ) =
        yInl (hW.noiseConn.cylindricalVectorIntegral F ω) +
          yInr (hW.noiseHiggs.cylindricalVectorIntegral G ω) := by
      simpa only [cutoffLinearJet, iteratedFDerivWithin_zero_apply, Prod.fst, Prod.snd] using hω
    exact (congrArg (inner ℝ (e i)) hValue).trans (hProjected.trans hJoint.symm)
  filter_upwards [ae_all_iff.2 hCoord] with ω hω
  exact InnerProductSpace.ext_inner_left_basis e.toBasis hω

private theorem exp_curvatureSup_le_of_admissible
    (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hC₀ : 2 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀)
    (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀) :
    Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
      (∫ s in 0..I.T, ⨆ x : Torus2, ‖curvature S (I.B s) x 0 1‖)) ≤
      I.T ^ (-deltaLossOf ϰ) := by
  let F s := curvature S (I.B s)
  let k := 2 * ‖S.bracket.toContinuousBilinearMap‖
  let U := ∫ s in 0..I.T, ⨆ x : Torus2, ‖F s x 0 1‖
  have hU : 0 ≤ U := by
    exact intervalIntegral.integral_nonneg hI.2.2.1.1.le
      (fun _ _ => Real.iSup_nonneg fun _ => norm_nonneg _)
  have hk : gronwallFactor k F 0 I.T = ENNReal.ofReal (Real.exp (k * U)) := by
    have hF := hI.2.2.2.2.1.twoFormL1LinfNorm_eq_ofReal_integral_curvatureSup hκ₁
    change twoFormL1LinfNorm F 0 I.T = ENNReal.ofReal U at hF
    rw [gronwallFactor, hF, ennrealExpMul_of_ne_top _ ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hU]
  apply (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hI.2.2.1.1.le _)).1
  rw [← hk]
  calc
    _ ≤ gronwallFactor C₀ F 0 I.T := gronwallFactor_mono_const hC₀ F 0 I.T
    _ ≤ lossFactor S C₀ ϰ I.T I.B := by
      unfold lossFactor
      exact le_mul_of_one_le_right zero_le (one_le_pow₀ (le_self_add.trans le_self_add))
    _ ≤ _ := hI.2.2.2.2.2.1

/-- Internal. The actual un-differentiated cutoff block has the pointwise Gaussian moment
bound and the Gaussian terminal-interval bound with its dyadic lag-width gain. -/
theorem exists_cutoffLinear_orderZero_moments (S : YMHSetting n 𝔤 V) :
    ∃ D > (0 : ℝ), ∀ {χ : ℝ → ℝ}, χ ∈ dyadicCutoffClass →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ},
        2 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ →
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → I.Admissible C₀ ϰ T₀ →
        ∀ (m j : ℕ) (x : Torus2),
          let L := fun ω t => (I.D ϰ ω m).ansatz.linear j t x
          let G := I.T ^ (-deltaLossOf ϰ)
          let d := ((((2 : ℝ) ^ j) ^ 2)⁻¹)
          (∀ t ∈ Icc 0 I.T, ∀ p : ℝ, 2 ≤ p →
            eLpNorm (fun ω => L ω t) (ENNReal.ofReal p) I.P ≤
              ENNReal.ofReal (Real.sqrt ((p + 2) * D) * G)) ∧
          ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ I.T →
            (∀ᵐ ω ∂I.P, IntervalIntegrable (L ω) volume a b) ∧
            Integrable (fun ω => ∫ t in a..b, L ω t) I.P ∧
            AEStronglyMeasurable (fun ω => ∫ t in a..b, L ω t) I.P ∧
            ∀ p : ℝ, 2 ≤ p →
              eLpNorm (fun ω => ∫ t in a..b, L ω t) (ENNReal.ofReal p) I.P ≤
                ENNReal.ofReal (Real.sqrt ((p + 2) * D *
                  ((b - a) * min (b - a) d)) * G) := by
  obtain ⟨C, hC, hRows⟩ :=
    exists_continuous_closedRows_lagLocalizedYKernel (n := n) (𝔤 := 𝔤) (V := V)
  let dimY : ℝ := Module.finrank ℝ Y
  let D := 1 + 32 * dimY * C
  have hD : 0 < D := by dsimp [D, dimY]; positivity
  refine ⟨D, hD, ?_⟩
  intro χ hχ Ω _ I C₀ ϰ T₀ hC₀ hT₀ hκ hκ₁ hI m j x L G d
  let : IsProbabilityMeasure I.P := hI.1
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨hProb, hW, ⟨hT, hTT₀⟩, hρ, hB, hLoss, hq, hp', hp⟩ := hI
  have hT₁ : I.T ≤ 1 := hTT₀.trans (hT₀.trans (by norm_num))
  obtain ⟨F, hCont, hF⟩ := hRows hB hκ₁ hT₁ hq hp hρ hχ.1 hχ.2.1 hχ.2.2.1
    (ε := ((2 : ℝ) ^ m)⁻¹) (N := (2 : ℝ) ^ j) (by positivity) (by positivity) x
  let K := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
    (∫ s in 0..I.T, ⨆ y : Torus2, ‖curvature S (I.B s) y 0 1‖))
  have hK : 0 ≤ K := Real.exp_nonneg _
  have hKG : K ≤ G := exp_curvatureSup_le_of_admissible I hC₀ hκ₁
    ⟨hProb, hW, ⟨hT, hTT₀⟩, hρ, hB, hLoss, hq, hp', hp⟩
  have hD₀ : dimY * C ≤ D := by
    have h : 0 ≤ dimY * C := by dsimp only [dimY]; positivity
    dsimp only [D]
    linarith
  have hD₁ : 32 * dimY * C ≤ D := le_add_of_nonneg_left zero_le_one
  have hMatch (t : ℝ) (ht : t ∈ Ioc 0 I.T) :
      (fun ω => L ω t) =ᵐ[I.P] hW.cylindricalVectorIntegral (F t) :=
    ae_cutoffLinear_eq_joint_integral I hχ hT₀ hκ₁
      ⟨hProb, hW, ⟨hT, hTT₀⟩, hρ, hB, hLoss, hq, hp', hp⟩ m j ht x
      (F t) (fun i => (hF t ⟨ht.1.le, ht.2⟩ i).1)
  refine ⟨?_, ?_⟩
  · intro t ht p hp₂
    by_cases ht₀ : 0 < t
    · rw [eLpNorm_congr_ae (hMatch t ⟨ht₀, ht.2⟩)]
      refine (hW.eLpNorm_cylindricalVectorIntegral_le_of_cutoffRows (F t) hp₂
        (fun i => (hF t ht i).2)).trans ?_
      apply ENNReal.ofReal_le_ofReal
      change Real.sqrt ((p + 2) * dimY * (C * K ^ 2)) ≤ _
      have hp₀ : 0 ≤ p + 2 := by linarith
      rw [show (p + 2) * dimY * (C * K ^ 2) = ((p + 2) * (dimY * C)) * K ^ 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hK]
      exact mul_le_mul (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hD₀ hp₀))
        hKG hK (Real.sqrt_nonneg _)
    · have hzero : t = 0 := le_antisymm (le_of_not_gt ht₀) ht.1
      have he : (fun ω => L ω t) = 0 := by
        funext ω
        change (I.D ϰ ω m).ansatz.linear j t x = 0
        rw [hzero]
        rw [cutoffLinear_eq_raw I hχ hρ]
        simp only [cutoffLinearConn, cutoffLinearHiggs, cutoffLinearBlock, pathwiseResponse,
          lt_irrefl, ite_false, map_zero, add_zero]
      rw [he, eLpNorm_zero]
      exact zero_le
  · intro a b ha hab hb
    let hAdm : I.Admissible C₀ ϰ T₀ :=
      ⟨hProb, hW, ⟨hT, hTT₀⟩, hρ, hB, hLoss, hq, hp', hp⟩
    obtain ⟨X₀, hX₀, hEq₀⟩ := ae_cutoffLinearRealizations I hχ hT₀ hκ hκ₁ hAdm
    have hSupport (t : ℝ) (ht : t ∈ Icc 0 I.T) (i : Fin (Module.finrank ℝ Y)) :
        ∀ᵐ z ∂(volume : Measure (ℝ × Torus2)),
          t - z.1 ∉ Icc 0 (16 * d) → (F t i : Lp Y 2 volume) z = 0 := by
      filter_upwards [(hF t ht i).1] with z hz hOut
      rw [hz, cylindricalKernelRowOn]
      by_cases hWin : z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) t
      · have hLag : ((2 : ℝ) ^ j) ^ 2 * (t - z.1) ∉ Icc (1 / 16 : ℝ) 16 := by
          intro h
          apply hOut
          refine ⟨sub_nonneg.mpr hWin.2, ?_⟩
          change t - z.1 ≤ 16 * (((2 : ℝ) ^ j) ^ 2)⁻¹
          rw [← div_eq_mul_inv]
          exact (le_div_iff₀ (by positivity)).2 (by simpa only [mul_comm] using h.2)
        rw [indicator_of_mem hWin, cylindricalKernelRow_eq_adjoint,
          lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem _ hχ.2.2.1 _ _ _ _ _ _ _ hLag]
        simp
      · exact indicator_of_notMem hWin _
    obtain ⟨X, hX, hXFixed, hXI⟩ := exists_wiener_lagRow_interval_moments hW hT.le
      (R := 16 * d) (M := C * K ^ 2) (by dsimp [d]; positivity) (by positivity) F hCont
      (fun t ht i => (hF t ht i).2) hSupport
    let η := volume.restrict (Ioc a b)
    have hM₀ : Measurable (fun z : ℝ × Ω => X₀ m j (z.2, z.1, x)) :=
      (hX₀ m j).measurable.comp (measurable_snd.prodMk (measurable_fst.prodMk measurable_const))
    have hFib : ∀ᵐ ω ∂I.P, (fun t => L ω t) =ᵐ[η] fun t => X (t, ω) := by
      have hPairs : ∀ᵐ t ∂η, ∀ᵐ ω ∂I.P, X₀ m j (ω, t, x) = X (t, ω) := by
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))]
          with t ht
        have ht' : t ∈ Ioc 0 I.T := ⟨ha.trans_lt ht.1, ht.2.trans hb⟩
        have ht'' : t ∈ Icc 0 I.T := ⟨ht'.1.le, ht'.2⟩
        filter_upwards [hEq₀, hMatch t ht', hXFixed t ht''] with ω h₀ h₁ h₂
        exact ((h₀ m j).2 t ht'' x).trans (h₁.trans h₂.symm)
      have hSwap :=
        (Measure.ae_ae_comm (μ := η) (ν := I.P) (measurableSet_eq_fun hM₀ hX)).1 hPairs
      filter_upwards [hSwap, hEq₀] with ω hω he
      filter_upwards [hω, ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))]
        with t htx ht
      exact (((he m j).2 t ⟨ha.trans ht.1.le, ht.2.trans hb⟩ x).symm.trans htx)
    obtain ⟨hPaths, hInt, _, hMom⟩ := hXI ha hab hb
    have hAe : (fun ω => ∫ t in a..b, L ω t) =ᵐ[I.P] fun ω => ∫ t in a..b, X (t, ω) := by
      filter_upwards [hFib] with ω hω
      simp only [intervalIntegral.integral_of_le hab]
      exact integral_congr_ae hω
    have hInt' := hInt.congr hAe.symm
    refine ⟨?_, hInt', hInt'.aestronglyMeasurable, fun p hp₂ => ?_⟩
    · filter_upwards [hFib, hPaths] with ω he hw
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hw ⊢
      exact hw.1.congr he.symm
    · rw [eLpNorm_congr_ae hAe]
      refine (hMom p hp₂).trans ?_
      apply ENNReal.ofReal_le_ofReal
      have hp₀ : 0 ≤ p + 2 := by linarith
      have hlen := sub_nonneg.mpr hab
      have hd : 0 ≤ d := by dsimp [d]; positivity
      have hmin : min (b - a) (2 * (16 * d)) ≤ 32 * min (b - a) d := by
        rw [mul_min_of_nonneg _ _ (by norm_num : 0 ≤ (32 : ℝ))]
        refine le_min ((min_le_left _ _).trans (le_mul_of_one_le_left hlen (by norm_num))) ?_
        exact (min_le_right _ _).trans_eq (by ring)
      rw [show (p + 2) * dimY * ((b - a) * min (b - a) (2 * (16 * d)) * (C * K ^ 2)) =
        ((p + 2) * (dimY * C) * ((b - a) * min (b - a) (2 * (16 * d)))) * K ^ 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hK]
      apply mul_le_mul (Real.sqrt_le_sqrt ?_) hKG hK (Real.sqrt_nonneg _)
      calc
        _ ≤ (p + 2) * (dimY * C) * ((b - a) * (32 * min (b - a) d)) := by gcongr
        _ = (p + 2) * (32 * dimY * C) * ((b - a) * min (b - a) d) := by ring
        _ ≤ _ := by gcongr

end CutoffRows

end YangMillsGlobal.Proofs.CutoffEnhancement

end
