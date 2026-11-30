/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffPathwiseRegularityThree

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.LinearAlgebra.Multilinear.Basis
import YangMillsGlobal.Stochastic.CylindricalDyadicReconstruction
import YangMillsGlobal.Stochastic.CylindricalKernelTerminalRegulator
import YangMillsGlobal.Stochastic.CylindricalKernelParametricFrom

/-!
# Smooth limits of lag-weighted noise path integrals

Mixed terminal jets of positive-cutoff differences agree with closed Wiener rows. The row
bounds give a jointly continuous realization on the product of the cutoff interval and a
lifted terminal slab. This realization yields both the integrated maximal estimate and uniform
jet convergence. Positive-cutoff continuity identifies the limits from rational approximation,
and periodicity transports the convergence from a period cube to the full cover.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Pointwise Topology

namespace YangMillsGlobal.Proofs

private abbrev Cover := Fin 2 → ℝ
private abbrev Terminal := ℝ × Cover

section Slices

variable {X Y F : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem contDiffOn_iteratedFDerivWithin_smooth {f : X → F} {Q : Set X}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f Q) (hQ : UniqueDiffOn ℝ Q) (k : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (iteratedFDerivWithin ℝ k f Q) Q := by
  induction k with
  | zero =>
    rw [iteratedFDerivWithin_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ X F).symm.toContinuousLinearEquiv.contDiff
      |>.comp_contDiffOn hf
  | succ k ih =>
    rw [iteratedFDerivWithin_succ_eq_comp_left]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => X) F).symm
      |>.toContinuousLinearEquiv.contDiff.comp_contDiffOn (ih.fderivWithin hQ (by simp))

private theorem contDiffOn_iteratedFDerivWithin_slices {f : X × Y → F}
    {S : Set X} {Q : Set Y} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (S ×ˢ Q))
    (hS : UniqueDiffOn ℝ S) (hQ : UniqueDiffOn ℝ Q) (k : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : X × Y => iteratedFDerivWithin ℝ k (fun z => f (p.1, z)) Q p.2)
      (S ×ˢ Q) := by
  let A := S ×ˢ Q
  let L := ContinuousLinearMap.inr ℝ X Y
  let R := ContinuousMultilinearMap.compContinuousLinearMapL (ι := Fin k) (F := F)
    (fun _ => L)
  have hA : UniqueDiffOn ℝ A := hS.prod hQ
  refine (R.contDiff.comp_contDiffOn
    (contDiffOn_iteratedFDerivWithin_smooth hf hA k)).congr fun p hp => ?_
  let a : X × Y := (p.1, 0)
  let g (u : X × Y) := f (u + a)
  let U := (fun u : X × Y => u + a) ⁻¹' A
  have hUeq : U = (fun u : X × Y => u + -a) '' A := by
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
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) g U :=
    hf.comp (contDiff_id.add contDiff_const).contDiffOn fun _ hz => hz
  have hp₁ : p.1 ∈ S := hp.1
  have hpre : L ⁻¹' U = Q := by ext z; simp [U, A, L, a, hp₁]
  have hx : L p.2 ∈ U := by change p.2 ∈ L ⁻¹' U; rw [hpre]; exact hp.2
  have hpreU : UniqueDiffOn ℝ (L ⁻¹' U) := hpre ▸ hQ
  have h := L.iteratedFDerivWithin_comp_right hg hU hpreU hx (i := k) (by simp)
  rw [hpre] at h
  change iteratedFDerivWithin ℝ k (g ∘ L) Q p.2 =
    (iteratedFDerivWithin ℝ k g U (L p.2)).compContinuousLinearMap (fun _ => L) at h
  have hgL : g ∘ L = fun z => f (p.1, z) := by funext z; simp [g, L, a]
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
  have hh : iteratedFDerivWithin ℝ k g U (L p.2) = iteratedFDerivWithin ℝ k f A p := by
    change iteratedFDerivWithin ℝ k (fun u => f (u + a)) U (L p.2) = _
    rw [iteratedFDerivWithin_comp_add_right, hUtrans, hadd]
  rw [hgL, hh] at h
  exact h

private theorem hasDerivAt_jet_along_line {f : X → F} {Q : Set X}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f Q) (hQ : UniqueDiffOn ℝ Q)
    {z : X} (hz : z ∈ Q) {t : ℝ} {k : ℕ} (v : Fin (k + 1) → X)
    (hline : ∀ᶠ u in 𝓝 t, z + (u - t) • v 0 ∈ Q) :
    HasDerivAt (fun u => iteratedFDerivWithin ℝ k f Q (z + (u - t) • v 0) (Fin.tail v))
      (iteratedFDerivWithin ℝ (k + 1) f Q z v) t := by
  have h := ((contDiffOn_iteratedFDerivWithin_smooth hf hQ k).differentiableOn
    (by simp) z hz).hasFDerivWithinAt
  have hl : HasDerivAt (fun u : ℝ => z + (u - t) • v 0) (v 0) t := by
    simpa only [id_eq, sub_self, one_smul] using
      (((hasDerivAt_id t).sub_const t).smul_const (v 0)).const_add z
  let he := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => X) F (Fin.tail v)
  rw [iteratedFDerivWithin_succ_apply_left]
  simpa only [he, Function.comp_def, ContinuousMultilinearMap.apply_apply] using
    he.hasFDerivAt.comp_hasDerivAt t (h.comp_hasDerivAt_of_eq t hl hline (by simp))

end Slices

section Rows

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E}

private theorem exists_periodCube_rep (y : Torus2) :
    ∃ ξ : Cover, ξ ∈ Icc 0 (fun _ => 2 * Real.pi) ∧ torusProj ξ = y := by
  have h (i : Fin 2) : ∃ u ∈ Icc (0 : ℝ) (2 * Real.pi),
      (u : AddCircle (2 * Real.pi)) = y i := by
    have hmem : y i ∈ ((↑) : ℝ → AddCircle (2 * Real.pi)) '' Icc 0 (0 + 2 * Real.pi) := by
      rw [AddCircle.coe_image_Icc_eq]
      exact mem_univ _
    simpa only [zero_add, mem_image] using hmem
  choose ξ hξ hξ' using h
  exact ⟨ξ, ⟨fun i => (hξ i).1, fun i => (hξ i).2⟩, funext hξ'⟩

omit [FiniteDimensional ℝ E] in
private theorem contDiffOn_terminalKernelJet
    {Q : Set Terminal} (hQ : UniqueDiffOn ℝ Q)
    {J : Terminal → ℝ → Torus2 → E →L[ℝ] E}
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × Cover) × Terminal => J p.2 p.1.1 (torusProj p.1.2))
      ((Ioi (0 : ℝ) ×ˢ univ) ×ˢ Q)) (k : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × Cover) × Terminal =>
        iteratedFDerivWithin ℝ k (fun z => J z p.1.1 (torusProj p.1.2)) Q p.2)
      ((Ioi (0 : ℝ) ×ˢ univ) ×ˢ Q) :=
  contDiffOn_iteratedFDerivWithin_slices hJ
    (isOpen_Ioi.uniqueDiffOn.prod uniqueDiffOn_univ) hQ k

/-- Internal. Mixed terminal derivatives of a smooth pathwise realization of cylindrical
rows agree almost surely with the corresponding differentiated rows. -/
theorem exists_ae_terminalJet_eq_cylindricalKernelRow
    (hW : IsCylindricalWiener 𝓕 P W) {r H : ℝ≥0} (hr : 0 < r) (hrH : r ≤ H)
    {Q : Set (ℝ × (Fin 2 → ℝ))} (hQ : UniqueDiffOn ℝ Q)
    {J : (ℝ × (Fin 2 → ℝ)) → ℝ → Torus2 → E →L[ℝ] E}
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × (Fin 2 → ℝ)) × (ℝ × (Fin 2 → ℝ)) =>
        J p.2 p.1.1 (torusProj p.1.2)) ((Ioi (0 : ℝ) ×ˢ univ) ×ˢ Q))
    {V : Ω → (ℝ × (Fin 2 → ℝ)) → E}
    (hV : ∀ sample, ContDiffOn ℝ (⊤ : ℕ∞) (V sample) Q)
    (j : Fin (Module.finrank ℝ E))
    (hBase : ∀ z ∈ interior Q, ∃ F : cylindricalIntervalClosure E,
      (F : Lp E 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (J z) j r H ∧
      (fun sample => inner ℝ (stdOrthonormalBasis ℝ E j) (V sample z)) =ᵐ[P]
        hW.cylindricalIntegration F) :
    ∀ (k : ℕ) (v : Fin k → ℝ × (Fin 2 → ℝ)) z, z ∈ interior Q →
      ∃ G : cylindricalIntervalClosure E,
        (G : Lp E 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn (fun s y => iteratedFDerivWithin ℝ k (fun z => J z s y)
            Q z v) j r H ∧
        (fun sample => inner ℝ (stdOrthonormalBasis ℝ E j)
          (iteratedFDerivWithin ℝ k (V sample) Q z v)) =ᵐ[P] hW.cylindricalIntegration G := by
  classical
  let L := innerSL ℝ (stdOrthonormalBasis ℝ E j)
  let D : Set (ℝ × Cover) := Ioi (0 : ℝ) ×ˢ univ
  let R (k : ℕ) (v : Fin k → Terminal) (z : Terminal) (s : ℝ) (y : Torus2) :=
    iteratedFDerivWithin ℝ k (fun z => J z s y) Q z v
  have hR (k : ℕ) (v : Fin k → Terminal) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : (ℝ × Cover) × Terminal =>
        R k v p.2 p.1.1 (torusProj p.1.2)) (D ×ˢ Q) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Terminal) (E →L[ℝ] E) v).contDiff
      |>.comp_contDiffOn (contDiffOn_terminalKernelJet hQ hJ k)
  have hJz {s : ℝ} (hs : 0 < s) (y : Torus2) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => J z s y) Q := by
    obtain ⟨y, rfl⟩ := torusProj_surjective y
    have hi : ContDiff ℝ (⊤ : ℕ∞) (fun z : Terminal => ((s, y), z)) :=
      contDiff_const.prodMk contDiff_id
    exact hJ.comp hi.contDiffOn (fun _ h => ⟨⟨hs, mem_univ _⟩, h⟩)
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hS : Icc (r : ℝ) (H : ℝ) ⊆ Ioi (0 : ℝ) := fun _ h => hr'.trans_le h.1
  intro k
  induction k with
  | zero =>
    intro v z hz
    simpa only [iteratedFDerivWithin_zero_apply] using hBase z hz
  | succ k ih =>
    intro v z hz
    let line (u : ℝ) : Terminal := z + u • v 0
    have hl : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
    obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.1
      ((isOpen_interior.preimage hl).mem_nhds
        (show line 0 ∈ interior Q by simpa [line] using hz))
    let t := d / 2
    let p (u : ℝ) : Terminal := line (u - t)
    have ht : t ∈ Ioo (0 : ℝ) d := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
    have hp (u : ℝ) (hu : u ∈ Icc (0 : ℝ) d) : p u ∈ interior Q := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by dsimp [t]; linarith [hu.1], by dsimp [t]; linarith [hu.2]⟩
    have hpt : p t = z := by simp [p, line]
    have hp' : ContDiff ℝ (⊤ : ℕ∞) p := by dsimp [p, line]; fun_prop
    have hpLine (u w : ℝ) : p w = p u + (w - u) • v 0 := by
      dsimp [p, line]
      rw [add_assoc, ← add_smul]
      congr 2
      ring
    have hdLine {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) d) {f : Terminal → E →L[ℝ] E}
        (hf : ContDiffOn ℝ (⊤ : ℕ∞) f Q) :
        HasDerivAt (fun w => iteratedFDerivWithin ℝ k f Q (p w) (Fin.tail v))
          (iteratedFDerivWithin ℝ (k + 1) f Q (p u) v) u := by
      have hmem : ∀ᶠ w in 𝓝 u, p u + (w - u) • v 0 ∈ Q := by
        filter_upwards [Ioo_mem_nhds hu.1 hu.2] with w hw
        rw [← hpLine]
        exact interior_subset (hp w (Ioo_subset_Icc_self hw))
      simpa only [← hpLine] using hasDerivAt_jet_along_line hf hQ
        (interior_subset (hp u (Ioo_subset_Icc_self hu))) v hmem
    have hchoose (u : Ioo (0 : ℝ) d) := ih (Fin.tail v) (p u) (hp u (Ioo_subset_Icc_self u.2))
    choose F hF hFV using hchoose
    let F' (u : ℝ) : cylindricalIntervalClosure E := if hu : u ∈ Ioo (0 : ℝ) d
      then F ⟨u, hu⟩ else 0
    have hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ × Cover =>
        R (k + 1) v z s.1 (torusProj s.2)) D :=
      (hR (k + 1) v).comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun _ h => ⟨h, interior_subset hz⟩)
    obtain ⟨G, hG⟩ := exists_cylindricalKernelSlabInput (R (k + 1) v z) j hrH hS hSmooth
    let B : Set Cover := Icc 0 (fun _ => 2 * Real.pi)
    let C : Set ((ℝ × Cover) × ℝ) := (Icc (r : ℝ) (H : ℝ) ×ˢ B) ×ˢ Icc 0 d
    have hC : IsCompact C := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
    have hCp : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (ℝ × Cover) × ℝ =>
        R (k + 1) v (p q.2) q.1.1 (torusProj q.1.2)) C :=
      (hR (k + 1) v).comp (contDiff_fst.prodMk (hp'.comp contDiff_snd)).contDiffOn
        (fun _ h => ⟨⟨hS h.1.1, mem_univ _⟩, interior_subset (hp _ h.2)⟩)
    obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hCp.continuousOn
    refine ⟨G, hG, ?_⟩
    have hG' : (G : Lp E 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (R (k + 1) v (p t)) j r H := hpt ▸ hG
    have h := ae_eq_pathwise_deriv_of_cylindricalKernelRows hW ht (le_max_right M 0)
      (F := F') (J := fun u => R k (Fin.tail v) (p u)) (J' := fun u => R (k + 1) v (p u))
      (fun u hu => by simpa only [F', dite_eq_left hu] using hF ⟨u, hu⟩) hG'
      (fun u hu s hs y => hdLine hu (hJz (hr'.trans hs.1) y))
      (fun u hu s hs y => ?_)
      (V := fun u sample => L (iteratedFDerivWithin ℝ k (V sample) Q (p u) (Fin.tail v)))
      (fun u hu => by simpa only [F', L, dite_eq_left hu, innerSL_apply_apply] using hFV ⟨u, hu⟩)
      (D := fun sample => L (iteratedFDerivWithin ℝ (k + 1) (V sample) Q (p t) v)) ?_
    · simpa only [hpt, L, innerSL_apply_apply] using h
    · obtain ⟨ξ, hξ, rfl⟩ := exists_periodCube_rep y
      exact (hM ((s, ξ), u) ⟨⟨⟨hs.1.le, hs.2⟩, hξ⟩, Ioo_subset_Icc_self hu⟩).trans
        (le_max_left _ _)
    · refine ae_of_all _ fun sample => ?_
      have hmem : ∀ᶠ w in 𝓝 t, p t + (w - t) • v 0 ∈ Q := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with w hw
        rw [← hpLine]
        exact interior_subset (hp w (Ioo_subset_Icc_self hw))
      have hd := hasDerivAt_jet_along_line (hV sample) hQ
        (interior_subset (hp t (Ioo_subset_Icc_self ht))) v hmem
      simpa only [← hpLine, Function.comp_def] using L.hasFDerivAt.comp_hasDerivAt t hd

private theorem contDiffOn_weightedKernel_source_terminal {T c : ℝ}
    {A : ℝ → (Torus2 → E) → Torus2 → E}
    {K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hK : IsFundamentalSolOn A T K)
    {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : (ℝ × Cover) × Terminal =>
      zeroExtendedLagKernel K a p.2.1 (torusProj p.2.2) p.1.1 (torusProj p.1.2))
      ((Ioi (0 : ℝ) ×ˢ univ) ×ˢ (Ioc c T ×ˢ univ)) := by
  let g (p : (ℝ × Cover) × Terminal) : (ℝ × Terminal) × Cover := ((p.1.1, p.2), p.1.2)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := by dsimp [g]; fun_prop
  exact (contDiffOn_zeroExtendedLagKernel hK ha hδ ha₀).comp hg.contDiffOn
    (fun _ h => ⟨⟨h.1.1, ⟨h.2.1.2, mem_univ _⟩⟩, mem_univ _⟩)

omit [IsProbabilityMeasure P] in
/-- Internal. Subtracting two positive lower cutoffs gives a proper source-window integral
of the same zero-extended lag-weighted kernel. -/
theorem weightedNoisePathIntegral_sub_eq_sourceWindow
    (hW : IsCylindricalWiener 𝓕 P W) (sample : Ω) {T : ℝ}
    {A : ℝ → (Torus2 → E) → Torus2 → E}
    {K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hK : IsFundamentalSolOn A T K)
    {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0)
    {r H : ℝ≥0} (hr : 0 < r) (hrH : r ≤ H) {t : ℝ} (hHt : (H : ℝ) ≤ t) (htT : t ≤ T)
    (x : Torus2) :
    noisePathIntegral (W sample) (fun s y => a (t - s) • K s y t x) r t -
      noisePathIntegral (W sample) (fun s y => a (t - s) • K s y t x) H t =
        noisePathIntegral (W sample) (zeroExtendedLagKernel K a t x) r H := by
  let J := zeroExtendedLagKernel K a t x
  let g (s : ℝ) := pairKernel (W sample s) (torusTimeDeriv J s)
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hrH' : (r : ℝ) ≤ H := by exact_mod_cast hrH
  let T₀ : ℝ≥0 := ⟨T, r.coe_nonneg.trans (hrH'.trans (hHt.trans htT))⟩
  have hS : Icc (r : ℝ) (T₀ : ℝ) ⊆ Ioi (0 : ℝ) := fun _ h => hr'.trans_le h.1
  have hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Cover => J p.1 (torusProj p.2))
      (Ioi (0 : ℝ) ×ˢ univ) := by
    obtain ⟨ξ, hξ⟩ := torusProj_surjective x
    let i (p : ℝ × Cover) : (ℝ × Terminal) × Cover := ((p.1, (t, ξ)), p.2)
    have hi : ContDiff ℝ (⊤ : ℕ∞) i := by dsimp [i]; fun_prop
    have hm : MapsTo i (Ioi (0 : ℝ) ×ˢ univ) ((Ioi 0 ×ˢ (Iic T ×ˢ univ)) ×ˢ univ) :=
      fun _ hp => ⟨⟨hp.1, ⟨htT, mem_univ ξ⟩⟩, hp.2⟩
    have hh := (contDiffOn_zeroExtendedLagKernel hK ha hδ ha₀).comp hi.contDiffOn hm
    simpa only [J, i, Function.comp_def, hξ] using hh
  have hg : ContinuousOn g (Icc (r : ℝ) T) :=
    hW.continuousOn_pairKernel_timeDerivative sample J isOpen_Ioi (r := r) (t := T₀) hS hJ
  have hHT := hHt.trans htT
  have hg₁ : IntervalIntegrable g volume r H :=
    (hg.mono (Icc_subset_Icc_right hHT)).intervalIntegrable_of_Icc hrH'
  have hg₂ : IntervalIntegrable g volume H T :=
    (hg.mono (Icc_subset_Icc_left hrH')).intervalIntegrable_of_Icc hHT
  rw [noisePathIntegral_eq_fixedUpper_zeroExtendedLagKernel _ K hδ ha₀
    (hrH'.trans hHt) htT, noisePathIntegral_eq_fixedUpper_zeroExtendedLagKernel _ K
    hδ ha₀ hHt htT]
  change -pairKernel (W sample r) (J r) - (∫ s in (r : ℝ)..T, g s) -
    (-pairKernel (W sample H) (J H) - (∫ s in (H : ℝ)..T, g s)) =
    pairKernel (W sample H) (J H) - pairKernel (W sample r) (J r) -
      (∫ s in (r : ℝ)..(H : ℝ), g s)
  rw [← intervalIntegral.integral_add_adjacent_intervals hg₁ hg₂]
  abel

/-- Internal. At an interior terminal point, each mixed jet of a difference of two truncated
integrals is the closed Wiener integral of the evaluated kernel jet on the intervening window. -/
theorem exists_ae_terminalJet_sub_eq_cylindricalVectorIntegral
    (hW : IsCylindricalWiener 𝓕 P W) {T : ℝ}
    {A : ℝ → (Torus2 → E) → Torus2 → E}
    {K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hK : IsFundamentalSolOn A T K)
    {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0)
    {r H : ℝ≥0} (hr : 0 < r) (hrH : r ≤ H)
    {z : ℝ × (Fin 2 → ℝ)} (hz : z.1 ∈ Ioo (H : ℝ) T)
    (k : ℕ) (v : Fin k → ℝ × (Fin 2 → ℝ)) :
    let Q := Ioc (0 : ℝ) T ×ˢ (univ : Set (Fin 2 → ℝ))
    let U (q : ℝ) (sample : Ω) (z : ℝ × (Fin 2 → ℝ)) :=
      noisePathIntegral (W sample) (fun s y => a (z.1 - s) • K s y z.1 (torusProj z.2)) q z.1
    ∃ F : Fin (Module.finrank ℝ E) → cylindricalIntervalClosure E,
      (∀ j, (F j : Lp E 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (fun s y => iteratedFDerivWithin ℝ k
          (fun z : ℝ × (Fin 2 → ℝ) => zeroExtendedLagKernel K a z.1 (torusProj z.2) s y)
          Q z v) j r H) ∧
      (fun sample => (iteratedFDerivWithin ℝ k (U r sample) Q z -
        iteratedFDerivWithin ℝ k (U H sample) Q z) v) =ᵐ[P] hW.cylindricalVectorIntegral F := by
  classical
  intro Q U
  let D : Set Terminal := Ioc (H : ℝ) T ×ˢ univ
  let J (w : Terminal) := zeroExtendedLagKernel K a w.1 (torusProj w.2)
  have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_Ioc _ _).prod uniqueDiffOn_univ
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hrH' : (r : ℝ) ≤ H := by exact_mod_cast hrH
  have hHT : (H : ℝ) < T := hz.1.trans hz.2
  have hS : Icc (r : ℝ) (H : ℝ) ⊆ Ioi (0 : ℝ) := fun _ h => hr'.trans_le h.1
  have hJ := contDiffOn_weightedKernel_source_terminal (c := (H : ℝ)) hK ha hδ ha₀
  have hsmall : ∀ sample, ContDiffOn ℝ (⊤ : ℕ∞) (U r sample) D := fun sample =>
    (contDiffOn_weightedNoisePathIntegral_cutoff hW sample hK ha hδ ha₀ hr'
      (hrH'.trans_lt hHT)).mono (fun _ h => ⟨⟨hrH'.trans_lt h.1.1, h.1.2⟩, h.2⟩)
  have hlarge : ∀ sample, ContDiffOn ℝ (⊤ : ℕ∞) (U H sample) D := fun sample =>
    contDiffOn_weightedNoisePathIntegral_cutoff hW sample hK ha hδ ha₀
      (hr'.trans_le hrH') hHT
  let V (sample : Ω) := U r sample - U H sample
  have hBase (j : Fin (Module.finrank ℝ E)) (w : Terminal) (hw : w ∈ interior D) :
      ∃ F : cylindricalIntervalClosure E,
        (F : Lp E 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn (J w) j r H ∧
        (fun sample => inner ℝ (stdOrthonormalBasis ℝ E j) (V sample w)) =ᵐ[P]
          hW.cylindricalIntegration F := by
    have hwD := interior_subset hw
    have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Cover => J w p.1 (torusProj p.2))
        (Ioi (0 : ℝ) ×ˢ univ) :=
      hJ.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ h => ⟨h, hwD⟩)
    obtain ⟨F, hF, he⟩ := hW.exists_ae_inner_noisePathIntegral_eq_cylindricalIntegration
      (J w) isOpen_Ioi hrH hS hsmooth j
    refine ⟨F, hF, ?_⟩
    filter_upwards [he] with sample h
    change inner ℝ (stdOrthonormalBasis ℝ E j) (U r sample w - U H sample w) = _
    rw [weightedNoisePathIntegral_sub_eq_sourceWindow hW sample hK ha hδ ha₀
      hr hrH hwD.1.1.le hwD.1.2]
    exact h
  have hn : Ioo (H : ℝ) T ×ˢ (univ : Set Cover) ∈ 𝓝 z := by
    change _ ∈ 𝓝 (z.1, z.2)
    rw [nhds_prod_eq]
    exact prod_mem_prod (Ioo_mem_nhds hz.1 hz.2) univ_mem
  have hzD : z ∈ interior D := mem_interior_iff_mem_nhds.mpr
    (mem_of_superset hn (fun _ h => ⟨Ioo_subset_Ioc_self h.1, h.2⟩))
  have hDQ : D =ᶠ[𝓝 z] Q := by
    filter_upwards [hn] with w hw
    have hwD : w ∈ D := ⟨Ioo_subset_Ioc_self hw.1, mem_univ _⟩
    have hwQ : w ∈ Q := ⟨⟨H.coe_nonneg.trans_lt hw.1.1, hw.1.2.le⟩, mem_univ _⟩
    simp [hwD, hwQ]
  have h (j : Fin (Module.finrank ℝ E)) :=
    exists_ae_terminalJet_eq_cylindricalKernelRow hW hr hrH hD hJ
      (fun sample => (hsmall sample).sub (hlarge sample)) j (hBase j) k v z hzD
  choose F hF he using h
  refine ⟨F, fun j => ?_, ?_⟩
  · have hR (s : ℝ) (y : Torus2) : iteratedFDerivWithin ℝ k (fun w => J w s y) D z =
        iteratedFDerivWithin ℝ k (fun w => J w s y) Q z :=
      iteratedFDerivWithin_congr_set hDQ k
    simpa only [hR] using hF j
  · filter_upwards [ae_all_iff.2 he] with sample hsample
    have hmem := interior_subset hzD
    have hk : ((k : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by simp
    have hsub := iteratedFDerivWithin_sub_apply (i := k) (((hsmall sample) z hmem).of_le hk)
      (((hlarge sample) z hmem).of_le hk) hD hmem
    have hQ (f : Terminal → E) :
        iteratedFDerivWithin ℝ k f D z = iteratedFDerivWithin ℝ k f Q z :=
      iteratedFDerivWithin_congr_set hDQ k
    let e := stdOrthonormalBasis ℝ E
    rw [← hQ (U r sample), ← hQ (U H sample), ← hsub]
    calc
      iteratedFDerivWithin ℝ k (V sample) D z v =
          ∑ j, inner ℝ (e j) (iteratedFDerivWithin ℝ k (V sample) D z v) • e j :=
        (e.sum_repr' _).symm
      _ = _ := Finset.sum_congr rfl fun j _ => congrArg (fun x : ℝ => x • e j) (hsample j)

end Rows

section Realization

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E}

private theorem dist_iccHomeoI_symm (a b : ℝ) (hab : a < b) (x y : unitInterval) :
    dist ((iccHomeoI a b hab).symm x) ((iccHomeoI a b hab).symm y) =
      (b - a) * dist x y := by
  rw [Subtype.dist_eq, Subtype.dist_eq, iccHomeoI_symm_apply_coe, iccHomeoI_symm_apply_coe,
    Real.dist_eq, Real.dist_eq, add_sub_add_right_eq_sub, ← mul_sub, abs_mul,
    abs_of_pos (sub_pos.mpr hab)]

/-- Internal. A bounded, terminal-Lipschitz family of early source kernels has a jointly
measurable continuous Wiener version with the square-root source-cutoff row bound. -/
theorem exists_continuous_terminalSourceCutoff_realization
    [MeasurableSpace E] [BorelSpace E] (hW : IsCylindricalWiener 𝓕 P W)
    {h b T : ℝ} (hh : 0 < h) (hb : b < T)
    (J : (ℝ × (Fin 2 → ℝ)) → ℝ → Torus2 → E →L[ℝ] E)
    (B D : ℝ≥0) :
    let S : Set (ℝ × (Fin 2 → ℝ)) := Icc b T ×ˢ Icc 0 (fun _ => 2 * Real.pi)
    (∀ z : S, KernelSmoothOnPositiveTails (J z) ⟨h, hh.le⟩) →
    (∀ z : S, ∀ s ∈ Ioc (0 : ℝ) h, ∀ y, ‖J z s y‖ ≤ (B : ℝ)) →
    (∀ s ∈ Ioc (0 : ℝ) h, ∀ y, LipschitzOnWith D (fun z => J z s y) S) →
    ∃ (F : S → Icc (0 : ℝ) h → Fin (Module.finrank ℝ E) → cylindricalIntervalClosure E)
      (V : (Icc (0 : ℝ) h × S) × Ω → E) (C : ℝ), 0 ≤ C ∧ Measurable V ∧
      (∀ sample, Continuous (fun p => V (p, sample))) ∧
      (∀ z r, (fun sample => V ((r, z), sample)) =ᵐ[P] hW.cylindricalVectorIntegral (F z r)) ∧
      (∀ z r j, (F z r j : Lp E 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (J z) j 0 r) ∧
      ∀ z r r', Real.sqrt (∑ j, ‖F z r j - F z r' j‖ ^ 2) ≤ C * dist r r' ^ (1 / 2 : ℝ) := by
  classical
  intro S hSmooth hB hD
  let I := unitInterval
  let X := Fin 4 → I
  let w := 2 * Real.pi
  have hw : 0 < w := mul_pos (by norm_num) Real.pi_pos
  let e₀ := iccHomeoI 0 h hh
  let e₁ := iccHomeoI b T hb
  let e₂ := iccHomeoI 0 w hw
  let u (x : X) : Icc (0 : ℝ) h := e₀.symm (x 0)
  let z (x : X) : S :=
    ⟨((e₁.symm (x 1) : ℝ), fun i : Fin 2 => (e₂.symm (x i.succ.succ) : ℝ)),
      (e₁.symm (x 1)).2, ⟨fun i => (e₂.symm (x i.succ.succ)).2.1,
        fun i => (e₂.symm (x i.succ.succ)).2.2⟩⟩
  let t (x : X) : ℝ≥0 := ⟨u x, (u x).2.1⟩
  let L : ℝ≥0 := ⟨max (T - b) w, (sub_pos.mpr hb).le.trans (le_max_left _ _)⟩
  have hu : LipschitzWith h.toNNReal u := by
    refine lipschitzWith_iff_dist_le_mul.2 fun x y => ?_
    rw [show dist (u x) (u y) = (h - 0) * dist (x 0) (y 0) from dist_iccHomeoI_symm _ _ hh _ _,
      sub_zero, Real.coe_toNNReal _ hh.le]
    exact mul_le_mul_of_nonneg_left (dist_le_pi_dist x y 0) hh.le
  have hz : LipschitzWith L z := by
    refine lipschitzWith_iff_dist_le_mul.2 fun x y => ?_
    change dist (z x : Terminal) (z y : Terminal) ≤ (L : ℝ) * dist x y
    rw [Prod.dist_eq, max_le_iff]
    constructor
    · change dist ((e₁.symm (x 1) : ℝ)) ((e₁.symm (y 1) : ℝ)) ≤ _
      rw [← Subtype.dist_eq, show dist (e₁.symm (x 1)) (e₁.symm (y 1)) =
        (T - b) * dist (x 1) (y 1) from dist_iccHomeoI_symm _ _ hb _ _]
      exact mul_le_mul (le_max_left _ _) (dist_le_pi_dist x y 1) dist_nonneg L.coe_nonneg
    · refine (dist_pi_le_iff (mul_nonneg L.coe_nonneg dist_nonneg)).2 fun i => ?_
      change dist ((e₂.symm (x i.succ.succ) : ℝ)) ((e₂.symm (y i.succ.succ) : ℝ)) ≤ _
      rw [← Subtype.dist_eq, show dist (e₂.symm (x i.succ.succ)) (e₂.symm (y i.succ.succ)) =
        (w - 0) * dist (x i.succ.succ) (y i.succ.succ) from dist_iccHomeoI_symm _ _ hw _ _,
        sub_zero]
      exact mul_le_mul (le_max_right _ _) (dist_le_pi_dist _ _ _) dist_nonneg L.coe_nonneg
  have hrows (x : X) := hW.exists_powerWindowIntegrationRows (J (z x))
    (l := 0) (t := t x) bot_le
    (fun r hr => by
      obtain ⟨U, hU, hinc, hJ⟩ := hSmooth (z x) r ⟨hr.1, hr.2.trans (u x).2.2⟩
      exact ⟨U, hU, (Icc_subset_Icc_right (u x).2.2).trans hinc, hJ⟩)
    (γ := 0) le_rfl (by norm_num) B
    (fun s hs y => by
      simpa only [neg_zero, Real.rpow_zero, mul_one] using
        hB (z x) s ⟨hs.1, hs.2.trans (u x).2.2⟩ y)
  choose F hF _ _ _ using hrows
  let l (_ : X) : Icc (0 : ℝ) h := ⟨0, le_rfl, hh.le⟩
  have hl : LipschitzWith 0 l := fun _ _ => by simp [l]
  have hDiam (x y : X) : edist x y ≤ ((1 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_one, edist_dist, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    apply (dist_pi_le_iff zero_le_one).2
    intro j
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    exact ⟨by linarith only [(x j).2.1, (y j).2.2],
      by linarith only [(x j).2.2, (y j).2.1]⟩
  obtain ⟨A, hA⟩ := exists_holderWith_cylindricalKernelRows_varyingWindows_of_power
    l u (fun x => (u x).2.1) (fun x => J (z x)) F 0 h.toNNReal B (D * L) 1
    hl hu hDiam (γ := 0) le_rfl (by norm_num) hF
    (fun x s hs y => by
      simpa only [neg_zero, Real.rpow_zero, mul_one] using
        hB (z x) s ⟨hs.1, hs.2.trans (u x).2.2⟩ y)
    (fun x y s hs v => by
      have hs₀ : s ∈ Ioc (0 : ℝ) h := ⟨(le_max_left _ _).trans_lt hs.1,
        (hs.2.trans (min_le_left _ _)).trans (u x).2.2⟩
      simpa only [neg_zero, Real.rpow_zero, mul_one, NNReal.coe_mul, mul_assoc,
        ← dist_eq_norm] using ((hD s hs₀ v).dist_le_mul _ (z x).2 _ (z y).2).trans
          (mul_le_mul_of_nonneg_left (hz.dist_le_mul x y) D.coe_nonneg))
  let C := Real.sqrt (Module.finrank ℝ E) * (A : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hRow (x y : X) :
      Real.sqrt (∑ j, ‖F x j - F y j‖ ^ 2) ≤ C * dist x y ^ (1 / 2 : ℝ) := by
    have h' := sqrt_sum_norm_sub_sq_le_of_holderWith F hA x y
    rw [sub_zero, Real.coe_toNNReal _ (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h'
    simpa only [C, mul_assoc] using h'
  obtain ⟨V, hVm, hVc, hVe⟩ := hW.exists_continuous_modification_unitBox_cylindricalVectorIntegral
    4 F (by norm_num : (0 : ℝ) < 1 / 2) hC hRow
  let enc (p : Icc (0 : ℝ) h × S) : X := Fin.cons (e₀ p.1)
    (Fin.cons (e₁ ⟨p.2.1.1, p.2.2.1⟩) (fun i => e₂ ⟨p.2.1.2 i, p.2.2.2.1 i, p.2.2.2.2 i⟩))
  have henc : Continuous enc := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i
    · change Continuous (fun p : Icc (0 : ℝ) h × S => e₀ p.1)
      exact e₀.continuous.comp continuous_fst
    · refine e₁.continuous.comp ?_
      exact (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _
    · refine e₂.continuous.comp ?_
      exact ((continuous_apply l).comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have hue (p : Icc (0 : ℝ) h × S) : u (enc p) = p.1 := by simp [u, enc]
  have hze (p : Icc (0 : ℝ) h × S) : z (enc p) = p.2 := by
    apply Subtype.ext
    apply Prod.ext
    · simp [z, enc, e₁]
    · funext i
      simp [z, enc]
  have hdist (r r' : Icc (0 : ℝ) h) (z : S) :
      dist (enc (r, z)) (enc (r', z)) ≤ h⁻¹ * dist r r' := by
    refine (dist_pi_le_iff (mul_nonneg (inv_nonneg.2 hh.le) dist_nonneg)).2 fun i => ?_
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i
    · change dist (e₀ r) (e₀ r') ≤ h⁻¹ * dist r r'
      have he := dist_iccHomeoI_symm 0 h hh (e₀ r) (e₀ r')
      simp only [← show e₀ = iccHomeoI 0 h hh by rfl, Homeomorph.symm_apply_apply, sub_zero] at he
      rw [he, ← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul]
    · exact (dist_self _).le.trans (mul_nonneg (inv_nonneg.2 hh.le) dist_nonneg)
    · exact (dist_self _).le.trans (mul_nonneg (inv_nonneg.2 hh.le) dist_nonneg)
  refine ⟨fun z r => F (enc (r, z)), fun p => V (enc p.1, p.2), C * (h⁻¹) ^ (1 / 2 : ℝ),
    mul_nonneg hC (Real.rpow_nonneg (inv_nonneg.2 hh.le) _),
    hVm.comp ((henc.measurable.comp measurable_fst).prodMk measurable_snd),
    fun sample => (hVc sample).comp henc, fun z r => hVe (enc (r, z)), ?_, ?_⟩
  · intro z r j
    have he : (t (enc (r, z)) : ℝ) = r := congrArg Subtype.val (hue (r, z))
    simpa only [he, hze, NNReal.coe_zero] using hF (enc (r, z)) j
  · intro z r r'
    refine (hRow (enc (r, z)) (enc (r', z))).trans ?_
    calc
      _ ≤ C * (h⁻¹ * dist r r') ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg (hdist r r' z) (by norm_num)) hC
      _ = _ := by rw [Real.mul_rpow (inv_nonneg.2 hh.le) dist_nonneg, ← mul_assoc]

end Realization

section WeightedRealization

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E} {T : ℝ}
  {A : ℝ → (Torus2 → E) → Torus2 → E}
  {K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}

private theorem exists_bound_weightedKernelJet_earlySlab
    (hK : IsFundamentalSolOn A T K)
    (hComp : ∀ {s r t : ℝ}, 0 < s → s < r → r < t → t ≤ T → ∀ y x,
      K s y t x = ∫ w, (K r w t x).comp (K s y r w))
    (hBound : ∀ b ∈ Ioc (0 : ℝ) T, ∀ δ > 0, ∃ M : ℝ,
      ∀ {s t : ℝ}, 0 < s → t ∈ Icc b T → δ ≤ t - s →
        ∀ x y : Torus2, ‖K s y t x‖ ≤ M)
    {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0)
    {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) T) (k : ℕ) :
    let S : Set Terminal := Icc b T ×ˢ Icc 0 (fun _ => 2 * Real.pi)
    let Q : Set Terminal := Ioc (0 : ℝ) T ×ˢ univ
    ∃ M : ℝ≥0, ∀ s ∈ Ioc (0 : ℝ) (b / 2), ∀ y z, z ∈ S →
      ‖iteratedFDerivWithin ℝ k
        (fun z : Terminal => zeroExtendedLagKernel K a z.1 (torusProj z.2) s y) Q z‖ ≤ (M : ℝ) := by
  intro S Q
  let c := b / 2
  have hc : 0 < c := half_pos hb.1
  have hcb : c < b := half_lt_self hb.1
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Ioc _ _).prod uniqueDiffOn_univ
  have hzQ {z} (hz : z ∈ S) : z ∈ Q :=
    ⟨⟨hb.1.trans_le hz.1.1, hz.1.2⟩, mem_univ _⟩
  let J (z : Terminal) := zeroExtendedLagKernel K a z.1 (torusProj z.2)
  have hJ := contDiffOn_weightedKernel_source_terminal (c := 0) hK ha hδ ha₀
  obtain ⟨M, hM₀, hM⟩ :=
    exists_bound_earlyWeightedKernel_terminalJets hK hComp hBound ha hc hcb hb.2.le k
  let D : Set ((ℝ × Cover) × Terminal) :=
    (Icc (c / 2) c ×ˢ Icc 0 (fun _ => 2 * Real.pi)) ×ˢ S
  have hD : IsCompact D := (isCompact_Icc.prod isCompact_Icc).prod
    (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨N, hN⟩ := hD.exists_bound_of_continuousOn
    ((contDiffOn_terminalKernelJet hQ (J := J) hJ k).continuousOn.mono
      (fun _ hp => ⟨⟨(half_pos hc).trans_le hp.1.1.1, mem_univ _⟩, hzQ hp.2⟩))
  refine ⟨⟨max M N, hM₀.trans (le_max_left _ _)⟩, ?_⟩
  intro s hs y z hz
  by_cases hs' : s ≤ c / 2
  · let Q' : Set Terminal := Ioc c T ×ˢ univ
    have he : Q =ᶠ[𝓝 z] Q' := by
      have hmem : ∀ᶠ w : Terminal in 𝓝 z, c < w.1 :=
        continuous_fst.continuousAt.eventually (Ioi_mem_nhds (hcb.trans_le hz.1.1))
      filter_upwards [hmem] with w hw
      change (w.1 ∈ Ioc 0 T ∧ w.2 ∈ univ) = (w.1 ∈ Ioc c T ∧ w.2 ∈ univ)
      simp [hw, hc.trans hw]
    rw [iteratedFDerivWithin_congr_set he k]
    exact (hM s ⟨hs.1, hs'⟩ y z hz).trans (le_max_left _ _)
  · obtain ⟨ξ, hξ, rfl⟩ := exists_periodCube_rep y
    exact (hN ((s, ξ), z) ⟨⟨⟨le_of_not_ge hs', hs.2⟩, hξ⟩, hz⟩).trans (le_max_right _ _)

private theorem ae_cylindricalVectorIntegral_sub
    (hW : IsCylindricalWiener 𝓕 P W)
    (F G : Fin (Module.finrank ℝ E) → cylindricalIntervalClosure E) :
    (fun sample => hW.cylindricalVectorIntegral F sample - hW.cylindricalVectorIntegral G sample)
      =ᵐ[P] hW.cylindricalVectorIntegral (fun j => F j - G j) := by
  have hRow (j : Fin (Module.finrank ℝ E)) :
      (fun sample => hW.cylindricalIntegration (F j) sample -
        hW.cylindricalIntegration (G j) sample) =ᵐ[P] hW.cylindricalIntegration (F j - G j) := by
    rw [map_sub]
    exact (Lp.coeFn_sub _ _).symm
  filter_upwards [ae_all_iff.2 hRow] with sample hs
  simp only [IsCylindricalWiener.cylindricalVectorIntegral, ← Finset.sum_sub_distrib,
    ← sub_smul, hs]

private theorem cylindricalKernelRowOn_sub_windows
    (J : ℝ → Torus2 → E →L[ℝ] E) (j : Fin (Module.finrank ℝ E))
    {r H : ℝ} (hr : 0 ≤ r) (hrH : r ≤ H) :
    cylindricalKernelRowOn J j 0 H - cylindricalKernelRowOn J j 0 r =
      cylindricalKernelRowOn J j r H := by
  ext z
  by_cases h₁ : z.1 ≤ r
  · by_cases h₀ : 0 < z.1
    · have hh : z.1 ≤ H := h₁.trans hrH
      simp [cylindricalKernelRowOn, h₀, h₁, hh, not_lt_of_ge h₁]
    · have hr' : ¬ r < z.1 := not_lt_of_ge h₁
      simp [cylindricalKernelRowOn, h₀, hr']
  · have h' : r < z.1 := lt_of_not_ge h₁
    have h₀ : 0 < z.1 := hr.trans_lt h'
    by_cases hh : z.1 ≤ H <;> simp [cylindricalKernelRowOn, h₀, h₁, h', hh]

private theorem dense_terminalSlab_lt {b T : ℝ} (hb : b < T) :
    let S : Set Terminal := Icc b T ×ˢ Icc 0 (fun _ => 2 * Real.pi)
    Dense {z : S | z.1.1 < T} := by
  intro S
  let D : Set Terminal := Ico b T ×ˢ Icc 0 (fun _ => 2 * Real.pi)
  have hDS : D ⊆ S := fun _ h => ⟨Ico_subset_Icc_self h.1, h.2⟩
  have he : (Subtype.val : S → Terminal) '' {z : S | z.1.1 < T} = D := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w.2.1.1, hw⟩, w.2.2⟩
    · intro hz
      exact ⟨⟨z, hDS hz⟩, hz.1.2, rfl⟩
  intro z
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, he]
  change z.1 ∈ closure D
  rw [closure_prod_eq, closure_Ico hb.ne, isClosed_Icc.closure_eq]
  exact z.2

/-- Internal. Evaluated terminal jets of positive-cutoff differences are increments of a
jointly measurable continuous version of the early-source Wiener integrals. -/
theorem exists_continuous_weightedTerminalJet_sourceCutoff_realization
    [MeasurableSpace E] [BorelSpace E] (hW : IsCylindricalWiener 𝓕 P W)
    (hK : IsFundamentalSolOn A T K)
    (hComp : ∀ {s r t : ℝ}, 0 < s → s < r → r < t → t ≤ T → ∀ y x,
      K s y t x = ∫ w, (K r w t x).comp (K s y r w))
    (hBound : ∀ b ∈ Ioc (0 : ℝ) T, ∀ δ > 0, ∃ M : ℝ,
      ∀ {s t : ℝ}, 0 < s → t ∈ Icc b T → δ ≤ t - s →
        ∀ x y : Torus2, ‖K s y t x‖ ≤ M)
    {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0)
    {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) T) (k : ℕ) (v : Fin k → ℝ × (Fin 2 → ℝ)) :
    let S : Set (ℝ × (Fin 2 → ℝ)) := Icc b T ×ˢ Icc 0 (fun _ => 2 * Real.pi)
    let Q := Ioc (0 : ℝ) T ×ˢ (univ : Set (Fin 2 → ℝ))
    let I := Icc (0 : ℝ) (b / 2)
    let U (q : ℝ) (sample : Ω) (z : ℝ × (Fin 2 → ℝ)) :=
      noisePathIntegral (W sample) (fun s y => a (z.1 - s) • K s y z.1 (torusProj z.2)) q z.1
    ∃ (F : S → I → Fin (Module.finrank ℝ E) → cylindricalIntervalClosure E)
      (V : (I × S) × Ω → E) (C : ℝ), 0 ≤ C ∧ Measurable V ∧
      (∀ sample, Continuous (fun p => V (p, sample))) ∧
      (∀ z r, (fun sample => V ((r, z), sample)) =ᵐ[P] hW.cylindricalVectorIntegral (F z r)) ∧
      (∀ z r r', Real.sqrt (∑ j, ‖F z r j - F z r' j‖ ^ 2) ≤ C * dist r r' ^ (1 / 2 : ℝ)) ∧
      ∀ r r' : I, 0 < (r : ℝ) → 0 < (r' : ℝ) → ∀ᵐ sample ∂P, ∀ z : S,
        (iteratedFDerivWithin ℝ k (U r sample) Q z -
          iteratedFDerivWithin ℝ k (U r' sample) Q z) v =
          V ((r', z), sample) - V ((r, z), sample) := by
  classical
  intro S Q I U
  let J (z : Terminal) := zeroExtendedLagKernel K a z.1 (torusProj z.2)
  let G (s : ℝ) (y : Torus2) (z : Terminal) :=
    iteratedFDerivWithin ℝ k (fun w => J w s y) Q z
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Terminal) (E →L[ℝ] E) v
  let R (z : Terminal) (s : ℝ) (y : Torus2) := L (G s y z)
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Ioc _ _).prod uniqueDiffOn_univ
  have hhalf := half_lt_self hb.1
  have hhalfT := hhalf.trans hb.2
  have hSQ : S ⊆ Q := fun _ h => ⟨⟨hb.1.trans_le h.1.1, h.1.2⟩, mem_univ _⟩
  have hJ := contDiffOn_weightedKernel_source_terminal (c := 0) hK ha hδ ha₀
  have hG := contDiffOn_terminalKernelJet hQ (J := J) hJ k
  obtain ⟨B, hB⟩ := exists_bound_weightedKernelJet_earlySlab hK hComp hBound ha hδ ha₀ hb k
  obtain ⟨D, hD⟩ := exists_bound_weightedKernelJet_earlySlab
    hK hComp hBound ha hδ ha₀ hb (k + 1)
  have hGs (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) (b / 2)) (y : Torus2) :
      LipschitzOnWith D (G s y) S := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective y
    have hi : ContDiff ℝ (⊤ : ℕ∞) (fun p : Terminal => ((s, ξ), p)) :=
      contDiff_const.prodMk contDiff_id
    have hJs : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => J w s (torusProj ξ)) Q :=
      hJ.comp hi.contDiffOn (fun _ h => ⟨⟨hs.1, mem_univ _⟩, h⟩)
    have hd := contDiffOn_iteratedFDerivWithin_smooth hJs hQ k
    refine ((convex_Icc _ _).prod (convex_Icc _ _)).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (fun z hz => ((hd.differentiableOn (by simp) z (hSQ hz)).hasFDerivWithinAt.mono hSQ))
      fun z hz => ?_
    change ‖fderivWithin ℝ (G s (torusProj ξ)) Q z‖ ≤ (D : ℝ)
    rw [norm_fderivWithin_iteratedFDerivWithin]
    exact hD s hs (torusProj ξ) z hz
  obtain ⟨F, V, C, hC, hVm, hVc, hVe, hF, hRow⟩ :=
    exists_continuous_terminalSourceCutoff_realization hW (half_pos hb.1) hb.2 R
      (‖L‖₊ * B) (‖L‖₊ * D)
      (fun z r hr => ⟨Ioi 0, isOpen_Ioi, fun _ hs => hr.1.trans_le hs.1,
        L.contDiff.comp_contDiffOn (hG.comp (contDiff_id.prodMk contDiff_const).contDiffOn
          (fun _ h => ⟨h, hSQ z.2⟩))⟩)
      (fun z s hs y => (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (hB s hs y z z.2) (norm_nonneg _)))
      (fun s hs y => LipschitzOnWith.comp
        (L.lipschitzWith.lipschitzOnWith (s := univ)) (hGs s hs y) (mapsTo_univ _ _))
  refine ⟨F, V, C, hC, hVm, hVc, hVe, hRow, ?_⟩
  have pointwise (r r' : I) (hrr' : (r : ℝ) ≤ r') (hr : 0 < (r : ℝ))
      (z : S) (hz : z.1.1 < T) :
      (fun sample => (iteratedFDerivWithin ℝ k (U r sample) Q z -
        iteratedFDerivWithin ℝ k (U r' sample) Q z) v) =ᵐ[P]
        fun sample => V ((r', z), sample) - V ((r, z), sample) := by
    let l : ℝ≥0 := ⟨r, r.2.1⟩
    let u : ℝ≥0 := ⟨r', r'.2.1⟩
    have hu : (u : ℝ) < z.1.1 := (r'.2.2.trans_lt hhalf).trans_le z.2.1.1
    obtain ⟨H, hH, hHe⟩ := exists_ae_terminalJet_sub_eq_cylindricalVectorIntegral
      hW hK ha hδ ha₀ (r := l) (H := u) (NNReal.coe_pos.mp hr)
      (NNReal.coe_le_coe.mp hrr') ⟨hu, hz⟩ k v
    have he (j : Fin (Module.finrank ℝ E)) : H j = F z r' j - F z r j := by
      apply Subtype.ext
      apply Lp.ext
      refine (hH j).trans ?_
      have hsub := (Lp.coeFn_sub
        (F z r' j : Lp E 2 (volume : Measure (ℝ × Torus2))) (F z r j)).trans
        ((hF z r' j).sub (hF z r j))
      have hwin := cylindricalKernelRowOn_sub_windows (R z) j r.2.1 hrr'
      exact (hsub.trans (Filter.EventuallyEq.of_eq hwin)).symm
    refine hHe.trans ?_
    rw [show H = fun j => F z r' j - F z r j from funext he]
    exact (ae_cylindricalVectorIntegral_sub hW _ _).symm.trans ((hVe z r').sub (hVe z r)).symm
  intro r r' hr hr'
  obtain ⟨D₀, hDsub, hDc, hDd⟩ := (dense_terminalSlab_lt hb.2).exists_countable_dense_subset
  have he (z : S) (hz : z ∈ D₀) :
      (fun sample => (iteratedFDerivWithin ℝ k (U r sample) Q z -
        iteratedFDerivWithin ℝ k (U r' sample) Q z) v) =ᵐ[P]
        fun sample => V ((r', z), sample) - V ((r, z), sample) := by
    rcases le_total (r : ℝ) r' with h | h
    · exact pointwise r r' h hr z (hDsub hz)
    · filter_upwards [pointwise r' r h hr' z (hDsub hz)] with sample hs
      exact (by simpa only [sub_apply, neg_sub] using congrArg Neg.neg hs)
  filter_upwards [(ae_ball_iff hDc).2 he] with sample hs
  have hcont (q : I) (hq : 0 < (q : ℝ)) : Continuous (fun z : S =>
      iteratedFDerivWithin ℝ k (U q sample) Q z) := by
    let Q' : Set Terminal := Ioc (q : ℝ) T ×ˢ univ
    have hqT := q.2.2.trans_lt hhalfT
    have hdiff := contDiffOn_weightedNoisePathIntegral_cutoff hW sample hK ha hδ ha₀ hq hqT
    have hcont := hdiff.continuousOn_iteratedFDerivWithin (m := k) (by simp)
      ((uniqueDiffOn_Ioc _ _).prod uniqueDiffOn_univ)
    refine (hcont.comp_continuous continuous_subtype_val
      (fun z : S => ⟨⟨(q.2.2.trans_lt hhalf).trans_le z.2.1.1, z.2.1.2⟩, mem_univ _⟩)).congr ?_
    intro z
    have hset : Q' =ᶠ[𝓝 (z : Terminal)] Q := by
      have hmem : ∀ᶠ w : Terminal in 𝓝 (z : Terminal), (q : ℝ) < w.1 :=
        continuous_fst.continuousAt.eventually
          (Ioi_mem_nhds ((q.2.2.trans_lt hhalf).trans_le z.2.1.1))
      filter_upwards [hmem] with w hw
      change (w.1 ∈ Ioc (q : ℝ) T ∧ w.2 ∈ univ) = (w.1 ∈ Ioc 0 T ∧ w.2 ∈ univ)
      simp [hw, hq.trans hw]
    exact iteratedFDerivWithin_congr_set hset k
  have ha₁ : Continuous (fun z : S => (iteratedFDerivWithin ℝ k (U r sample) Q z -
      iteratedFDerivWithin ℝ k (U r' sample) Q z) v) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Terminal) E v).continuous.comp
      ((hcont r hr).sub (hcont r' hr'))
  have ha₂ : Continuous (fun z : S => V ((r', z), sample) - V ((r, z), sample)) :=
    ((hVc sample).comp (continuous_const.prodMk continuous_id)).sub
      ((hVc sample).comp (continuous_const.prodMk continuous_id))
  exact congrFun (Continuous.ext_on hDd ha₁ ha₂ hs)

end WeightedRealization

section MultilinearCoordinates

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : Type*} [Fintype D]

private noncomputable def reconstructMultilinear (B : Module.Basis D ℝ X) (k : ℕ) :
    ((Fin k → D) → F) →L[ℝ] (X [×k]→L[ℝ] F) :=
  ∑ v : Fin k → D,
    (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin k => X) F
      ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compContinuousLinearMap
        (fun i => (B.coord (v i)).toContinuousLinearMap))).comp
      (ContinuousLinearMap.proj v)

private theorem reconstructMultilinear_apply_eval (B : Module.Basis D ℝ X) {k : ℕ}
    (f : X [×k]→L[ℝ] F) :
    reconstructMultilinear B k (fun v => f (B ∘ v)) = f := by
  classical
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ => B)
  intro v
  change reconstructMultilinear B k (fun w => f (B ∘ w)) (B ∘ v) = f (B ∘ v)
  simp only [reconstructMultilinear, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousMultilinearMap.smulRightL_apply,
    ContinuousMultilinearMap.smulRight_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, LinearMap.coe_toContinuousLinearMap']
  rw [Finset.sum_eq_single v]
  · simp [Module.Basis.coord_apply]
  · intro w _ hw
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ w i := by
      by_contra! h
      exact hw (funext fun i => (h i).symm)
    have hz : (∏ i, B.coord (w i) ((B ∘ v) i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Module.Basis.coord_apply, hi])
    rw [hz, zero_smul]
  · simp

private theorem enorm_reconstructMultilinear_sq_le (B : Module.Basis D ℝ X) {k : ℕ}
    (w : (Fin k → D) → F) :
    ‖reconstructMultilinear B k w‖ₑ ^ 2 ≤
      (‖reconstructMultilinear (F := F) B k‖ₑ ^ 2) * ∑ v, ‖w v‖ₑ ^ 2 := by
  have hw : ‖w‖ₑ ^ 2 ≤ ∑ v, ‖w v‖ₑ ^ 2 := by
    have hr : ‖w‖ ≤ Real.sqrt (∑ v, ‖w v‖ ^ (2 : ℕ)) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun v => ?_
      rw [← Real.sqrt_sq (norm_nonneg (w v))]
      exact Real.sqrt_le_sqrt
        (Finset.single_le_sum (fun u _ => sq_nonneg ‖w u‖) (Finset.mem_univ v))
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) hr 2).trans_eq
      (Real.sq_sqrt (Finset.sum_nonneg fun v _ => sq_nonneg ‖w v‖))
    simpa only [ENNReal.ofReal_sum_of_nonneg (fun v _ => sq_nonneg ‖w v‖),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using ENNReal.ofReal_le_ofReal hsq
  calc
    _ ≤ (‖reconstructMultilinear (F := F) B k‖ₑ * ‖w‖ₑ) ^ (2 : ℕ) :=
      pow_le_pow_left' ((reconstructMultilinear (F := F) B k).le_opENorm w) 2
    _ ≤ _ := by rw [mul_pow]; gcongr

end MultilinearCoordinates

section MaximalEstimate

private theorem enorm_sub_sq_le {E : Type*} [NormedAddCommGroup E] (x y : E) :
    ‖x - y‖ₑ ^ (2 : ℕ) ≤ 2 * (‖x‖ₑ ^ (2 : ℕ) + ‖y‖ₑ ^ (2 : ℕ)) := by
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
    add_sq_le)

/-- Internal. The expected supremum of the squared terminal jet distances between positive
rational cutoffs at most ε is bounded by a constant times ε on the lifted terminal slab. -/
theorem exists_lintegral_iSup_rationalCutoff_weightedNoisePathIntegral_jets_sq_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E}
    (hW : IsCylindricalWiener 𝓕 P W) {T : ℝ}
    {A : ℝ → (Torus2 → E) → Torus2 → E}
    {K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hK : IsFundamentalSolOn A T K)
    (hComp : ∀ {s r t : ℝ}, 0 < s → s < r → r < t → t ≤ T → ∀ y x,
      K s y t x = ∫ w, (K r w t x).comp (K s y r w))
    (hBound : ∀ b ∈ Ioc (0 : ℝ) T, ∀ δ > 0, ∃ M : ℝ,
      ∀ {s t : ℝ}, 0 < s → t ∈ Icc b T → δ ≤ t - s →
        ∀ x y : Torus2, ‖K s y t x‖ ≤ M)
    {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0)
    {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) T) (k : ℕ) :
    let X := ℝ × (Fin 2 → ℝ)
    let Q := Ioc (0 : ℝ) T ×ˢ (univ : Set (Fin 2 → ℝ))
    let S : Set X := Icc b T ×ˢ Icc 0 (fun _ => 2 * Real.pi)
    let U (r : ℝ) (sample : Ω) (z : X) :=
      noisePathIntegral (W sample)
        (fun s y => a (z.1 - s) • K s y z.1 (torusProj z.2)) r z.1
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioc (0 : ℝ) (b / 2),
      let R := {q : ℚ // (q : ℝ) ∈ Ioc (0 : ℝ) ε}
      let M := fun sample : Ω => ⨆ r : R, ⨆ r' : R, ∑ j ∈ Finset.range (k + 4),
        ∫⁻ z in S, ‖iteratedFDerivWithin ℝ j (U r sample) Q z -
          iteratedFDerivWithin ℝ j (U r' sample) Q z‖ₑ ^ (2 : ℕ)
      AEMeasurable M P ∧ (∫⁻ sample, M sample ∂P) ≤ ENNReal.ofReal (C * ε) := by
  classical
  intro X Q S U
  let measurableNoiseFiber : MeasurableSpace E := borel E
  let borelNoiseFiber : BorelSpace E := ⟨rfl⟩
  let ι := Fin (Module.finrank ℝ X)
  let e : Module.Basis ι ℝ X := Module.finBasis ℝ X
  let J := Σ j : Fin (k + 4), Fin j.val → ι
  let I := Icc (0 : ℝ) (b / 2)
  let zeroI : I := ⟨0, le_rfl, (half_pos hb.1).le⟩
  let H (j : Fin (k + 4)) := reconstructMultilinear (F := E) e j.val
  let κ : ℝ≥0∞ := ∑ j, ‖H j‖ₑ ^ (2 : ℕ)
  have hκ : κ ≠ ⊤ := ENNReal.sum_ne_top.2 fun _ _ => ENNReal.pow_ne_top enorm_ne_top
  let ν : Measure S := (volume : Measure X).comap Subtype.val
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hν : ν univ < ⊤ := by
    change Measure.comap (Subtype.val : S → X) volume univ < ⊤
    rw [Measure.comap_apply _ Subtype.val_injective
      (fun _ ht => (MeasurableEmbedding.subtype_coe hS.measurableSet).measurableSet_image.mpr ht)
      _ MeasurableSet.univ, Subtype.coe_image_univ]
    exact hS.measure_lt_top
  let finiteTerminalMeasure : IsFiniteMeasure ν := ⟨hν⟩
  have inputs (j : J) := exists_continuous_weightedTerminalJet_sourceCutoff_realization
    hW hK hComp hBound ha hδ ha₀ hb j.1.val (e ∘ j.2)
  choose F V C hC hVm hVc hVe hRow he using inputs
  let C₀ := ∑ j, C j
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun j _ => hC j
  obtain ⟨D, hD⟩ := exists_lintegral_iSup_sourceCutoff_terminalJet_sq_le hW hC₀
  let L : ℝ≥0∞ := 4 * κ * ((Fintype.card J : ℝ≥0∞) * (ν univ * (D : ℝ≥0∞) ^ 2))
  have hL : L ≠ ⊤ := by
    dsimp [L]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hκ)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.mul_ne_top hν.ne (ENNReal.pow_ne_top ENNReal.coe_ne_top)))
  refine ⟨L.toReal, ENNReal.toReal_nonneg, fun ε hε => ?_⟩
  intro R M
  let q (r : R) : Icc (0 : ℝ) ε := ⟨r, r.2.1.le, r.2.2⟩
  let q' (r : R) : I := ⟨r, r.2.1.le, r.2.2.trans hε.2⟩
  let D₀ (j : J) (r : R) (p : Ω × S) :=
    V j ((q' r, p.2), p.1) - V j ((zeroI, p.2), p.1)
  let D₁ (j : J) (r r' : R) (p : Ω × S) := D₀ j r' p - D₀ j r p
  have hm (j : J) (r : I) : Measurable (fun p : S × Ω => V j ((r, p.1), p.2)) :=
    (hVm j).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hm₀ (j : J) (r : R) : Measurable (D₀ j r) := ((hm j (q' r)).sub (hm j zeroI)).comp
    measurable_swap
  have hm₁ (j : J) (r r' : R) : Measurable (D₁ j r r') := (hm₀ j r').sub (hm₀ j r)
  let P₀ (sample : Ω) := ⨆ r : R, ∑ j : J, ∫⁻ z, ‖D₀ j r (sample, z)‖ₑ ^ 2 ∂ν
  have hP₀ : Measurable P₀ := Measurable.iSup fun r => Finset.measurable_sum _ fun j _ =>
    ((hm₀ j r).enorm.pow_const 2).lintegral_prod_right'
  have hP₀bound : (∫⁻ sample, P₀ sample ∂P) ≤
      (Fintype.card J : ℝ≥0∞) * (ν univ * ((D : ℝ≥0∞) ^ 2 * ENNReal.ofReal ε)) :=
    hD (half_pos hb.1).le ν F (fun j z r sample => V j ((r, z), sample)) hm
      (fun j z => ae_of_all _ fun sample =>
        (hVc j sample).comp (continuous_id.prodMk continuous_const)) hVe
      (fun j z r r' => (hRow j z r r').trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ j)) (by positivity)))
      ε ⟨hε.1.le, hε.2⟩ q
  let G (j : Fin (k + 4)) (r r' : R) (p : Ω × S) := H j (fun v => D₁ ⟨j, v⟩ r r' p)
  let N (sample : Ω) := ⨆ r : R, ⨆ r' : R, ∑ j : Fin (k + 4),
    ∫⁻ z, ‖G j r r' (sample, z)‖ₑ ^ 2 ∂ν
  have hGm (j : Fin (k + 4)) (r r' : R) :
      Measurable (fun p => ‖G j r r' p‖ₑ ^ (2 : ℕ)) := by
    let jetBorel : MeasurableSpace (X [×j.val]→L[ℝ] E) := borel _
    let jetBorelSpace : BorelSpace (X [×j.val]→L[ℝ] E) := ⟨rfl⟩
    have hg : Measurable (G j r r') :=
      (H j).continuous.measurable.comp (Measurable.of_eval (fun v => hm₁ ⟨j, v⟩ r r'))
    exact hg.enorm.pow_const 2
  have hNm : Measurable N := Measurable.iSup fun r => Measurable.iSup fun r' =>
    Finset.measurable_sum _ fun j _ => (hGm j r r').lintegral_prod_right'
  have hMN : M =ᵐ[P] N := by
    have h (j : J) (r r' : R) := he j (q' r) (q' r') r.2.1 r'.2.1
    filter_upwards [ae_all_iff.2 fun j => ae_all_iff.2 fun r => ae_all_iff.2 fun r' => h j r r']
      with sample hs
    dsimp [M, N]
    refine iSup_congr fun r => iSup_congr fun r' => ?_
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← lintegral_subtype_comap hS.measurableSet]
    refine lintegral_congr fun z => ?_
    have ht (v : Fin j.val → ι) :
        D₁ ⟨j, v⟩ r r' (sample, z) =
          (iteratedFDerivWithin ℝ j.val (U r sample) Q z -
            iteratedFDerivWithin ℝ j.val (U r' sample) Q z) (e ∘ v) := by
      rw [hs ⟨j, v⟩ r r' z]
      dsimp [D₀, D₁]
      abel
    simp only [G, H, ht, reconstructMultilinear_apply_eval]
  refine ⟨hNm.aemeasurable.congr hMN.symm, ?_⟩
  rw [lintegral_congr_ae hMN, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hL]
  have hpoint (sample : Ω) : N sample ≤ (4 * κ) * P₀ sample := by
    refine iSup_le fun r => iSup_le fun r' => ?_
    have h₁ (r : R) : ∑ j : J, ∫⁻ z, ‖D₀ j r (sample, z)‖ₑ ^ 2 ∂ν ≤ P₀ sample :=
      le_iSup (fun r : R => ∑ j : J, ∫⁻ z, ‖D₀ j r (sample, z)‖ₑ ^ 2 ∂ν) r
    calc
      _ ≤ ∑ j : Fin (k + 4), κ * ∑ v : Fin j.val → ι,
          ∫⁻ z, ‖D₁ ⟨j, v⟩ r r' (sample, z)‖ₑ ^ 2 ∂ν := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hj (v : Fin j.val → ι) :
            Measurable (fun z : S => ‖D₁ ⟨j, v⟩ r r' (sample, z)‖ₑ ^ (2 : ℕ)) :=
          ((hm₁ ⟨j, v⟩ r r').comp (measurable_const.prodMk measurable_id)).enorm.pow_const 2
        rw [← lintegral_finsetSum _ (fun v _ => hj v), ← lintegral_const_mul' _ _ hκ]
        refine lintegral_mono fun z => (enorm_reconstructMultilinear_sq_le e _).trans ?_
        have hκj : ‖H j‖ₑ ^ (2 : ℕ) ≤ κ :=
          Finset.single_le_sum (f := fun i => ‖H i‖ₑ ^ (2 : ℕ))
            (fun _ _ => zero_le) (Finset.mem_univ j)
        exact mul_le_mul_left hκj _
      _ = κ * ∑ j : J, ∫⁻ z, ‖D₁ j r r' (sample, z)‖ₑ ^ 2 ∂ν := by
        rw [Finset.mul_sum, Fintype.sum_sigma]
        simp only [Finset.mul_sum]
      _ ≤ κ * (2 * ((∑ j : J, ∫⁻ z, ‖D₀ j r' (sample, z)‖ₑ ^ 2 ∂ν) +
          (∑ j : J, ∫⁻ z, ‖D₀ j r (sample, z)‖ₑ ^ 2 ∂ν))) := by
        refine mul_le_mul_right ?_ κ
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have hj : Measurable (fun z : S => ‖D₀ j r' (sample, z)‖ₑ ^ (2 : ℕ)) :=
          ((hm₀ j r').comp (measurable_const.prodMk measurable_id)).enorm.pow_const 2
        rw [← lintegral_add_left hj,
          ← lintegral_const_mul' _ _ (by norm_num)]
        exact lintegral_mono fun z => enorm_sub_sq_le _ _
      _ ≤ (4 * κ) * P₀ sample := by
        grw [h₁ r', h₁ r]
        rw [← two_mul]
        exact le_of_eq (by ring)
  calc
    (∫⁻ sample, N sample ∂P) ≤ ∫⁻ sample, (4 * κ) * P₀ sample ∂P := lintegral_mono hpoint
    _ = (4 * κ) * ∫⁻ sample, P₀ sample ∂P := lintegral_const_mul _ hP₀
    _ ≤ _ := by
      dsimp [L]
      simpa only [mul_assoc] using mul_le_mul_right hP₀bound (4 * κ)

end MaximalEstimate

section UniformConvergence

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E} {T : ℝ}
  {A : ℝ → (Torus2 → E) → Torus2 → E}
  {K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}

omit [FiniteDimensional ℝ E] in
private theorem terminalJet_eq_of_terminalSlab {b r : ℝ} (hr : 0 < r) (hrb : r < b)
    {z : Terminal} (hz : z.1 ≥ b) (f : Terminal → E) (k : ℕ) :
    iteratedFDerivWithin ℝ k f (Ioc r T ×ˢ univ) z =
      iteratedFDerivWithin ℝ k f (Ioc 0 T ×ˢ univ) z := by
  apply iteratedFDerivWithin_congr_set _ k
  have h : ∀ᶠ w : Terminal in 𝓝 z, r < w.1 :=
    continuous_fst.continuousAt.eventually (Ioi_mem_nhds (hrb.trans_le hz))
  filter_upwards [h] with w hw
  change (w.1 ∈ Ioc r T ∧ w.2 ∈ univ) = (w.1 ∈ Ioc 0 T ∧ w.2 ∈ univ)
  simp [hw, hr.trans hw]

open Classical in
private noncomputable def extendTerminalFamily {F : Type*} [Zero F]
    {I : Type*} {S : Set Terminal} (g : I × S → F) (r : I) (z : Terminal) : F :=
  if hz : z ∈ S then g (r, ⟨z, hz⟩) else 0

private theorem tendstoUniformlyOn_of_cutoff_continuous {F : Type*} [NormedAddCommGroup F]
    {h : ℝ} {S : Set Terminal} (hS : IsCompact S) {g : Icc (0 : ℝ) h × S → F}
    (hg : Continuous g) {I : Type*} {l : Filter I} {r : I → Icc (0 : ℝ) h}
    {r₀ : Icc (0 : ℝ) h} (hr : Tendsto r l (𝓝 r₀)) :
    TendstoUniformlyOn (fun i => extendTerminalFamily g (r i))
      (extendTerminalFamily g r₀) l S := by
  classical
  let compactCutoff : CompactSpace (Icc (0 : ℝ) h) := isCompact_iff_compactSpace.mp isCompact_Icc
  let compactSlab : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hu := CompactSpace.uniformContinuous_of_continuous hg
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨d, hd, h⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hr) d hd] with i hi z hz
  simp only [extendTerminalFamily, dite_eq_left hz]
  apply h
  simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm r₀ (r i)] using hi

private theorem ae_local_uniform_terminalJets_weightedNoisePathIntegral
    (hW : IsCylindricalWiener 𝓕 P W) (hK : IsFundamentalSolOn A T K)
    (hComp : ∀ {s r t : ℝ}, 0 < s → s < r → r < t → t ≤ T → ∀ y x,
      K s y t x = ∫ w, (K r w t x).comp (K s y r w))
    (hBound : ∀ b ∈ Ioc (0 : ℝ) T, ∀ δ > 0, ∃ M : ℝ,
      ∀ {s t : ℝ}, 0 < s → t ∈ Icc b T → δ ≤ t - s →
        ∀ x y : Torus2, ‖K s y t x‖ ≤ M)
    {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0)
    {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) T) :
    let Q : Set Terminal := Ioc (0 : ℝ) T ×ˢ univ
    let S : Set Terminal := Icc b T ×ˢ Icc 0 (fun _ => 2 * Real.pi)
    let U (r : ℝ) (sample : Ω) (z : Terminal) :=
      noisePathIntegral (W sample)
        (fun s y => a (z.1 - s) • K s y z.1 (torusProj z.2)) r z.1
    ∀ᵐ sample ∂P, ∀ k : ℕ, ∃ g : Terminal → Terminal [×k]→L[ℝ] E,
      TendstoUniformlyOn (fun r => iteratedFDerivWithin ℝ k (U r sample) Q)
        g (𝓝[>] (0 : ℝ)) S := by
  classical
  intro Q S U
  let measurableNoiseFiber : MeasurableSpace E := borel E
  let borelNoiseFiber : BorelSpace E := ⟨rfl⟩
  let ι := Fin (Module.finrank ℝ Terminal)
  let e : Module.Basis ι ℝ Terminal := Module.finBasis ℝ Terminal
  let I := Icc (0 : ℝ) (b / 2)
  let R := {q : ℚ // (q : ℝ) ∈ Ioo (0 : ℝ) (b / 2)}
  let inc (r : R) : I := ⟨r, r.2.1.le, r.2.2.le⟩
  obtain ⟨q₀, hq₀, hq₁⟩ := exists_rat_btwn (half_pos hb.1)
  let q : R := ⟨q₀, hq₀, hq₁⟩
  let w := 2 * Real.pi
  have hw : 0 < w := mul_pos (by norm_num) Real.pi_pos
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hSConv : Convex ℝ S := (convex_Icc _ _).prod (convex_Icc _ _)
  have hCube : UniqueDiffOn ℝ (Icc (0 : Cover) (fun _ => w)) :=
    uniqueDiffOn_convex (convex_Icc _ _) ⟨fun _ => w / 2,
      mem_interior_iff_mem_nhds.mpr
        (pi_Icc_mem_nhds (fun _ => half_pos hw) (fun _ => half_lt_self hw))⟩
  have hSUnique : UniqueDiffOn ℝ S :=
    (uniqueDiffOn_Icc hb.2).prod hCube
  have hsmall := half_lt_self hb.1
  have hrT (r : I) : (r : ℝ) < T := r.2.2.trans_lt (hsmall.trans hb.2)
  have hsub (r : I) : S ⊆ Ioc (r : ℝ) T ×ˢ (univ : Set Cover) :=
    fun _ h => ⟨⟨(r.2.2.trans_lt hsmall).trans_le h.1.1, h.1.2⟩, mem_univ _⟩
  have hdiff (sample : Ω) (r : I) (hr : 0 < (r : ℝ)) :
      ContDiffOn ℝ (⊤ : ℕ∞) (U r sample) (Ioc (r : ℝ) T ×ˢ univ) :=
    contDiffOn_weightedNoisePathIntegral_cutoff hW sample hK ha hδ ha₀ hr (hrT r)
  have hjet (sample : Ω) (r : I) (hr : 0 < (r : ℝ)) (k : ℕ) (z : S) :
      iteratedFDerivWithin ℝ k (U r sample) S z =
        iteratedFDerivWithin ℝ k (U r sample) Q z :=
    (iteratedFDerivWithin_subset (hsub r) hSUnique
      ((uniqueDiffOn_Ioc _ _).prod uniqueDiffOn_univ)
      ((hdiff sample r hr).of_le (by simp)) z.2).trans
      (terminalJet_eq_of_terminalSlab hr (r.2.2.trans_lt hsmall) z.2.1.1 _ _)
  have inputs (k : ℕ) (v : Fin k → ι) :=
    exists_continuous_weightedTerminalJet_sourceCutoff_realization
      hW hK hComp hBound ha hδ ha₀ hb k (e ∘ v)
  choose F V C _ _ hc _ _ he using inputs
  have hEvent (k : ℕ) (v : Fin k → ι) (r : R) := he k v (inc r) (inc q) r.2.1 hq₀
  filter_upwards [ae_all_iff.2 fun k => ae_all_iff.2 fun v => ae_all_iff.2 fun r => hEvent k v r]
    with sample hEvent
  let g (k : ℕ) (p : I × S) :=
    iteratedFDerivWithin ℝ k (U (inc q) sample) S p.2 +
      reconstructMultilinear (F := E) e k
        (fun v => V k v ((inc q, p.2), sample) - V k v (p, sample))
  have hg (k : ℕ) : Continuous (g k) := by
    have hD₀ := (hdiff sample (inc q) hq₀).mono (hsub (inc q))
    have hD := hD₀.continuousOn_iteratedFDerivWithin (m := k) (by simp) hSUnique
    exact (hD.domRestrict.comp continuous_snd).add
      ((reconstructMultilinear (F := E) e k).continuous.comp (continuous_pi fun v =>
        ((hc k v sample).comp (continuous_const.prodMk continuous_snd)).sub (hc k v sample)))
  let G (k : ℕ) := extendTerminalFamily (g k)
  have hRat (k : ℕ) (r : R) (z : S) :
      iteratedFDerivWithin ℝ k (U (inc r) sample) S z = G k (inc r) z := by
    have h (v : Fin k → ι) := hEvent k v r z
    have heq (v : Fin k → ι) : V k v ((inc q, z), sample) - V k v ((inc r, z), sample) =
        (iteratedFDerivWithin ℝ k (U (inc r) sample) S z -
          iteratedFDerivWithin ℝ k (U (inc q) sample) S z) (e ∘ v) := by
      rw [hjet sample (inc r) r.2.1, hjet sample (inc q) hq₀]
      exact (h v).symm
    simp only [G, extendTerminalFamily, dite_eq_left z.2, g, heq,
      reconstructMultilinear_apply_eval, add_sub_cancel]
  have hReal (r : I) (hr : (r : ℝ) ∈ Ioo (0 : ℝ) (b / 2)) :
      ∀ k, EqOn (iteratedFDerivWithin ℝ k (U r sample) S) (G k r) S := by
    obtain ⟨u, _, hru, hu⟩ := Real.exists_seq_rat_strictAnti_tendsto (r : ℝ)
    let rseq (n : ℕ) : R := if hn : ((u n : ℚ) : ℝ) ∈ Ioo (0 : ℝ) (b / 2)
      then ⟨u n, hn⟩ else q
    have hn : ∀ᶠ n in atTop, ((u n : ℚ) : ℝ) ∈ Ioo (0 : ℝ) (b / 2) :=
      hu.eventually (Ioo_mem_nhds hr.1 hr.2)
    have hur : Tendsto (fun n => inc (rseq n)) atTop (𝓝 r) := by
      rw [tendsto_subtype_rng]
      refine hu.congr' ?_
      filter_upwards [hn] with n h
      change (u n : ℝ) = (rseq n : ℝ)
      rw [show rseq n = ⟨u n, h⟩ from dite_eq_left h]
    have hUnif (k : ℕ) : TendstoUniformlyOn
        (fun n => iteratedFDerivWithin ℝ k (U (inc (rseq n)) sample) S) (G k r) atTop S := by
      refine (tendstoUniformlyOn_of_cutoff_continuous hS (hg k) hur).congr ?_
      exact Filter.Eventually.of_forall fun n z hz => (hRat k (rseq n) ⟨z, hz⟩).symm
    obtain ⟨f, _, hfj⟩ := exists_contDiffOn_of_tendstoUniformlyOn_jets hSConv hSUnique
      (Filter.Eventually.of_forall fun n =>
        (hdiff sample (inc (rseq n)) (rseq n).2.1).mono (hsub (inc (rseq n)))) hUnif
    have hEq : EqOn f (U r sample) S := by
      intro z hz
      let cut (p : I) : Icc ((r : ℝ) / 2) b :=
        ⟨max (p : ℝ) ((r : ℝ) / 2), le_max_right _ _,
          max_le (p.2.2.trans hsmall.le) ((half_lt_self hr.1).le.trans
            (r.2.2.trans hsmall.le))⟩
      have hcut : Continuous cut := (continuous_subtype_val.max continuous_const).subtype_mk _
      have hcutr : (cut r : ℝ) = r := max_eq_left (half_lt_self hr.1).le
      have hC := continuous_weightedNoisePathIntegral_positive_cutoffs hW sample hK ha hδ ha₀
        (half_pos hr.1) ((half_lt_self hr.1).le.trans (r.2.2.trans hsmall.le)) hb.2.le
        (isCompact_Icc : IsCompact (Icc (0 : Cover) (fun _ => 2 * Real.pi)))
      have hlim := (hC.continuousAt (x := (cut r, (⟨z.1, hz.1⟩, ⟨z.2, hz.2⟩)))).tendsto.comp
        ((hcut.continuousAt.tendsto.comp hur).prodMk_nhds tendsto_const_nhds)
      have hlim' : Tendsto (fun n => U (inc (rseq n)) sample z) atTop (𝓝 (U r sample z)) := by
        rw [← hcutr]
        refine hlim.congr' ?_
        filter_upwards [hn] with n hn'
        have hlow : (r : ℝ) / 2 ≤ (u n : ℝ) := (half_lt_self hr.1).le.trans (hru n).le
        change U (max (inc (rseq n) : ℝ) ((r : ℝ) / 2)) sample z =
          U (inc (rseq n)) sample z
        rw [show rseq n = ⟨u n, hn'⟩ from dite_eq_left hn']
        exact congrArg (fun t => U t sample z) (max_eq_left hlow)
      have hlimf := ((continuousMultilinearCurryFin0 ℝ Terminal E).continuous.tendsto _).comp
        ((hUnif 0).tendsto_at hz)
      rw [← hfj 0 hz] at hlimf
      exact tendsto_nhds_unique hlimf hlim'
    intro k z hz
    exact (iteratedFDerivWithin_congr hEq hz k).symm.trans (hfj k hz)
  intro k
  let zeroI : I := ⟨0, le_rfl, (half_pos hb.1).le⟩
  let cut (r : ℝ) : I := projIcc 0 (b / 2) (half_pos hb.1).le r
  have hcut : Continuous cut := continuous_projIcc
  have hcut0 : cut 0 = zeroI := projIcc_of_mem _ zeroI.2
  refine ⟨G k zeroI, ?_⟩
  have ht : Tendsto cut (𝓝[>] (0 : ℝ)) (𝓝 zeroI) := by
    rw [← hcut0]
    exact hcut.continuousAt.continuousWithinAt
  refine (tendstoUniformlyOn_of_cutoff_continuous hS (hg k) ht).congr ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos hb.1)] with r hr z hz
  have hrI : r ∈ Icc (0 : ℝ) (b / 2) := Ioo_subset_Icc_self hr
  have he : cut r = ⟨r, hrI⟩ := projIcc_of_mem _ hrI
  rw [he]
  exact (hReal ⟨r, hrI⟩ hr k hz).symm.trans (hjet sample ⟨r, hrI⟩ hr.1 k ⟨z, hz⟩)

end UniformConvergence

private theorem iteratedFDerivWithin_eq_of_torusProj_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T t : ℝ} {x y : Cover} (hxy : torusProj x = torusProj y)
    (f : ℝ → Torus2 → E) (k : ℕ) :
    let Q : Set Terminal := Ioc (0 : ℝ) T ×ˢ univ
    iteratedFDerivWithin ℝ k (fun z : Terminal => f z.1 (torusProj z.2)) Q (t, x) =
      iteratedFDerivWithin ℝ k (fun z : Terminal => f z.1 (torusProj z.2)) Q (t, y) := by
  intro Q
  let d : Terminal := (0, y - x)
  let g (z : Terminal) := f z.1 (torusProj z.2)
  have htranslate : (fun z : Terminal => g (z + d)) = g := by
    funext z
    have hp : torusProj (z.2 + (y - x)) = torusProj z.2 := by
      funext i
      have he := congrFun hxy i
      change ((z.2 i + (y i - x i) : ℝ) : AddCircle (2 * Real.pi)) = _
      rw [AddCircle.coe_add, AddCircle.coe_sub]
      change (z.2 i : AddCircle _) + (torusProj y i - torusProj x i) = torusProj z.2 i
      rw [← he, sub_self, add_zero]
      rfl
    change f (z.1 + 0) (torusProj (z.2 + (y - x))) = f z.1 (torusProj z.2)
    rw [add_zero, hp]
  have hQ : d +ᵥ Q = Q := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨by simpa [d, vadd_eq_add] using hw.1, mem_univ _⟩
    · intro hz
      refine ⟨z - d, ⟨by simpa [d] using hz.1, mem_univ _⟩, ?_⟩
      simp [vadd_eq_add]
  have hxy' : (t, x) + d = (t, y) := by simp [d]
  have h := iteratedFDerivWithin_comp_add_right (𝕜 := ℝ) (f := g) (s := Q) k d (t, x)
  rw [htranslate, hQ, hxy'] at h
  exact h

/-- Internal (#106; L7848–7873, L1692–1716). For a fundamental solution with the composition
identity and positive-gap kernel bounds, and a smooth lag weight vanishing near zero, almost
surely the truncated noise path integrals converge as the lower cutoff tends to zero, with every
terminal jet converging uniformly on positive terminal slabs, to a function that is smooth on the
positive slab. -/
theorem ae_exists_smooth_limit_weightedNoisePathIntegral
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E}
    (hW : IsCylindricalWiener 𝓕 P W)
    {T : ℝ} (hT : 0 < T)
    {A : ℝ → (Torus2 → E) → Torus2 → E} {K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hK : IsFundamentalSolOn A T K)
    (hComp : ∀ {s r t : ℝ}, 0 < s → s < r → r < t → t ≤ T → ∀ y x,
      K s y t x = ∫ z, (K r z t x).comp (K s y r z))
    (hBound : ∀ b ∈ Ioc (0 : ℝ) T, ∀ δ > 0, ∃ M : ℝ,
      ∀ {s t : ℝ}, 0 < s → t ∈ Icc b T → δ ≤ t - s →
        ∀ x y : Torus2, ‖K s y t x‖ ≤ M)
    (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0) :
    ∀ᵐ ω ∂P, ∃ U : ℝ × (Fin 2 → ℝ) → E,
      let Q := Ioc (0 : ℝ) T ×ˢ (univ : Set (Fin 2 → ℝ))
      let Uᵣ := fun r (z : ℝ × (Fin 2 → ℝ)) =>
        noisePathIntegral (W ω) (fun s y => a (z.1 - s) • K s y z.1 (torusProj z.2)) r z.1
      ContDiffOn ℝ (⊤ : ℕ∞) U Q ∧
      ∀ b ∈ Ioc (0 : ℝ) T, ∀ k : ℕ,
        TendstoUniformlyOn (fun r => iteratedFDerivWithin ℝ k (Uᵣ r) Q)
          (iteratedFDerivWithin ℝ k U Q) (𝓝[>] (0 : ℝ))
          (Icc b T ×ˢ (univ : Set (Fin 2 → ℝ))) := by
  classical
  let R := {q : ℚ // (q : ℝ) ∈ Ioo (0 : ℝ) T}
  have hEvent (q : R) := ae_local_uniform_terminalJets_weightedNoisePathIntegral
    hW hK hComp hBound ha hδ ha₀ q.2
  filter_upwards [ae_all_iff.2 hEvent] with sample hEvent
  let Q : Set Terminal := Ioc (0 : ℝ) T ×ˢ univ
  let Uᵣ (r : ℝ) (z : Terminal) :=
    noisePathIntegral (W sample) (fun s y => a (z.1 - s) • K s y z.1 (torusProj z.2)) r z.1
  let L := 𝓝[>] (0 : ℝ)
  let J (k : ℕ) (r : ℝ) := iteratedFDerivWithin ℝ k (Uᵣ r) Q
  let S (b : ℝ) : Set Terminal := Icc b T ×ˢ univ
  let G (k : ℕ) (z : Terminal) : Terminal [×k]→L[ℝ] E := limUnder L (fun r => J k r z)
  let U (z : Terminal) := continuousMultilinearCurryFin0 ℝ Terminal E (G 0 z)
  choose ξ hξ hξeq using exists_periodCube_rep
  let π (z : Terminal) : Terminal := (z.1, ξ (torusProj z.2))
  have hperiod (k : ℕ) (r : ℝ) (z : Terminal) : J k r z = J k r (π z) :=
    iteratedFDerivWithin_eq_of_torusProj_eq (hξeq (torusProj z.2)).symm
      (fun t x => noisePathIntegral (W sample) (fun s y => a (t - s) • K s y t x) r t) k
  have hG (b : ℝ) (hb : b ∈ Ioc (0 : ℝ) T) (k : ℕ) :
      TendstoUniformlyOn (J k) (G k) L (S b) := by
    obtain ⟨q, hq, hqb⟩ := exists_rat_btwn hb.1
    let q' : R := ⟨q, hq, hqb.trans_le hb.2⟩
    obtain ⟨g, hg⟩ := hEvent q' k
    have hp (z : Terminal) (hz : z ∈ S b) :
        π z ∈ Icc (q : ℝ) T ×ˢ Icc 0 (fun _ => 2 * Real.pi) :=
      ⟨⟨hqb.le.trans hz.1.1, hz.1.2⟩, hξ (torusProj z.2)⟩
    have h := (hg.comp π).mono (fun z hz => hp z hz)
    have h' : TendstoUniformlyOn (J k) (g ∘ π) L (S b) :=
      h.congr (Filter.Eventually.of_forall fun r z _ => (hperiod k r z).symm)
    exact h'.congr_right (fun z hz => ((h'.tendsto_at hz).limUnder_eq).symm)
  have hlam (b : ℝ) (hb : b ∈ Ioo (0 : ℝ) T) :
      ContDiffOn ℝ (⊤ : ℕ∞) U (S b) ∧
      ∀ k, EqOn (iteratedFDerivWithin ℝ k U (S b)) (G k) (S b) := by
    have hsU : UniqueDiffOn ℝ (S b) := (uniqueDiffOn_Icc hb.2).prod uniqueDiffOn_univ
    have hDiff : ∀ᶠ r in L, ContDiffOn ℝ (⊤ : ℕ∞) (Uᵣ r) (S b) := by
      filter_upwards [Ioo_mem_nhdsGT hb.1] with r hr
      exact (contDiffOn_weightedNoisePathIntegral_cutoff hW sample hK ha hδ ha₀
        hr.1 (hr.2.trans hb.2)).mono fun z hz =>
          ⟨⟨hr.2.trans_le hz.1.1, hz.1.2⟩, mem_univ _⟩
    have hConv (k : ℕ) : TendstoUniformlyOn
        (fun r => iteratedFDerivWithin ℝ k (Uᵣ r) (S b)) (G k) L (S b) := by
      refine (hG b ⟨hb.1, hb.2.le⟩ k).congr ?_
      filter_upwards [Ioo_mem_nhdsGT hb.1] with r hr z hz
      have hs : S b ⊆ Ioc r T ×ˢ (univ : Set Cover) :=
        fun _ hw => ⟨⟨hr.2.trans_le hw.1.1, hw.1.2⟩, mem_univ _⟩
      have hDiff' := contDiffOn_weightedNoisePathIntegral_cutoff hW sample hK ha hδ ha₀
        hr.1 (hr.2.trans hb.2)
      exact ((iteratedFDerivWithin_subset hs hsU
        ((uniqueDiffOn_Ioc _ _).prod uniqueDiffOn_univ) (hDiff'.of_le (by simp)) hz).trans
          (terminalJet_eq_of_terminalSlab hr.1 hr.2 hz.1.1 _ k)).symm
    obtain ⟨f, hf, he⟩ := exists_contDiffOn_of_tendstoUniformlyOn_jets
      ((convex_Icc _ _).prod convex_univ) hsU hDiff hConv
    have hEq : EqOn U f (S b) := fun z hz => by
      dsimp [U]
      rw [← he 0 hz]
      rfl
    refine ⟨hf.congr hEq, fun k z hz => ?_⟩
    exact (iteratedFDerivWithin_congr hEq hz k).trans (he k hz)
  refine ⟨U, ?_, ?_⟩
  · intro z hz
    let b := z.1 / 2
    have hb : b ∈ Ioo (0 : ℝ) T := ⟨half_pos hz.1.1,
      (div_le_div_of_nonneg_right hz.1.2 (by norm_num)).trans_lt (half_lt_self hT)⟩
    have hzS : z ∈ S b := ⟨⟨(half_lt_self hz.1.1).le, hz.1.2⟩, mem_univ _⟩
    apply ((hlam b hb).1 z hzS).mono_of_mem_nhdsWithin
    have hleft : ∀ᶠ w : Terminal in 𝓝 z, b < w.1 :=
      continuous_fst.continuousAt.eventually (Ioi_mem_nhds (half_lt_self hz.1.1))
    filter_upwards [hleft.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hwQ
    exact ⟨⟨hw.le, hwQ.1.2⟩, mem_univ _⟩
  · intro b hb k
    refine (hG b hb k).congr_right ?_
    intro z hz
    let c := b / 2
    have hc : c ∈ Ioo (0 : ℝ) T := ⟨half_pos hb.1, (half_lt_self hb.1).trans_le hb.2⟩
    have hcb : c < b := half_lt_self hb.1
    have hS : S c =ᶠ[𝓝 z] Q := by
      have hleft : ∀ᶠ w : Terminal in 𝓝 z, c < w.1 :=
        continuous_fst.continuousAt.eventually (Ioi_mem_nhds (hcb.trans_le hz.1.1))
      filter_upwards [hleft] with w hw
      change (w.1 ∈ Icc c T ∧ w.2 ∈ univ) = (w.1 ∈ Ioc 0 T ∧ w.2 ∈ univ)
      simp [hw.le, hc.1.trans hw]
    exact ((hlam c hc).2 k ⟨⟨hcb.le.trans hz.1.1, hz.1.2⟩, hz.2⟩).symm.trans
      (iteratedFDerivWithin_congr_set hS k)

end YangMillsGlobal.Proofs

end
