/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffPathwiseRegularityTwo
public import YangMillsGlobal.Stochastic.CylindricalKernelCovariance
public import YangMillsGlobal.Stochastic.CylindricalKernelLimit
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Constructions.UnitInterval

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import YangMillsGlobal.Stochastic.CylindricalKernelChaining
import YangMillsGlobal.Stochastic.CylindricalDyadicReconstruction
import YangMillsGlobal.Stochastic.CylindricalKernelTerminalRegulator
import YangMillsGlobal.Stochastic.CylindricalTerminalBandDerivativeBounds
import YangMillsGlobal.Stochastic.CylindricalTimeIntegralVersion

/-! # Identification of positive-cutoff terminal derivatives -/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace YangMillsGlobal.Proofs

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- Internal. A pathwise derivative and a quadratic-mean derivative at the same point agree
almost surely whenever the original functions agree almost surely at each nearby parameter. -/
theorem ae_eq_quadraticMean_deriv_of_pathwise_deriv
    {S : Set ℝ} (hS : IsOpen S) {t : ℝ} (ht : t ∈ S)
    {F : ℝ → Lp ℝ 2 P} {G : Lp ℝ 2 P} (hF : HasDerivAt F G t)
    {V : ℝ → Ω → ℝ} {D : Ω → ℝ} (hV : ∀ u ∈ S, V u =ᵐ[P] F u)
    (hD : ∀ᵐ ω ∂P, HasDerivAt (fun u => V u ω) (D ω) t) :
    D =ᵐ[P] G := by
  classical
  obtain ⟨s, hs⟩ := exists_seq_tendsto (𝓝[≠] t)
  let v (n : ℕ) := if s n ∈ S then s n else t
  have hvS (n : ℕ) : v n ∈ S := by
    by_cases h : s n ∈ S <;> simp [v, h, ht]
  have hv : Tendsto v atTop (𝓝[≠] t) := by
    refine hs.congr' ?_
    filter_upwards [hs.eventually (mem_nhdsWithin_of_mem_nhds (hS.mem_nhds ht))]
      with n hn
    exact (ite_eq_left hn).symm
  let L (n : ℕ) : Lp ℝ 2 P := slope F t (v n)
  have hL : Tendsto L atTop (𝓝 G) := hF.tendsto_slope.comp hv
  have hEq (n : ℕ) : (L n : Ω → ℝ) =ᵐ[P] fun ω => slope (fun u => V u ω) t (v n) := by
    change (slope F t (v n) : Ω → ℝ) =ᵐ[P] _
    rw [slope_def_module]
    filter_upwards [Lp.coeFn_smul ((v n - t)⁻¹) (F (v n) - F t), Lp.coeFn_sub (F (v n)) (F t),
      hV (v n) (hvS n), hV t ht] with ω hsmul hsub hu h₀
    rw [hsmul, Pi.smul_apply, hsub, Pi.sub_apply, ← hu, ← h₀, slope_def_module]
  obtain ⟨ns, hns, hω⟩ := (tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
  filter_upwards [hD, hω, ae_all_iff.2 hEq] with ω hd hg he
  exact tendsto_nhds_unique ((hd.tendsto_slope.comp hv).comp hns.tendsto_atTop)
    (hg.congr fun n => he (ns n))

section PositiveWindow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E}

private theorem hasDerivAt_cylindricalKernelRowOn
    {L t r H : ℝ} (ht : t ∈ Ioo (0 : ℝ) L)
    {J J' : ℝ → ℝ → Torus2 → E →L[ℝ] E} {C : ℝ} (hC : 0 ≤ C)
    {j : Fin (Module.finrank ℝ E)}
    {F : ℝ → cylindricalIntervalClosure E} {G : cylindricalIntervalClosure E}
    (hF : ∀ u ∈ Ioo (0 : ℝ) L, (F u : Lp E 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (J u) j r H)
    (hG : (G : Lp E 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (J' t) j r H)
    (hDeriv : ∀ u ∈ Ioo (0 : ℝ) L, ∀ s ∈ Ioc r H, ∀ y : Torus2,
      HasDerivAt (fun v => J v s y) (J' u s y) u)
    (hBound : ∀ u ∈ Ioo (0 : ℝ) L, ∀ s ∈ Ioc r H, ∀ y : Torus2, ‖J' u s y‖ ≤ C) :
    HasDerivAt (fun u => (F u : Lp E 2 (volume : Measure (ℝ × Torus2))))
      (G : Lp E 2 (volume : Measure (ℝ × Torus2))) t := by
  let μ : Measure (ℝ × Torus2) := volume
  let B : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc r H
  let e := stdOrthonormalBasis ℝ E j
  let A : (E →L[ℝ] E) →L[ℝ] E := (ContinuousLinearMap.apply ℝ E e).comp
    (ContinuousLinearMap.adjoint (𝕜 := ℝ)).toLinearIsometry.toContinuousLinearMap
  have hB : MeasurableSet B := measurableSet_Ioc.preimage measurable_fst
  have hμ : μ B ≠ ∞ := by
    have hprod : B = Ioc r H ×ˢ (univ : Set Torus2) := by
      ext z
      simp [B]
    rw [hprod, show μ = volume from rfl, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hrow (K : ℝ → Torus2 → E →L[ℝ] E) :
      cylindricalKernelRowOn K j r H = B.indicator (fun z => A (K z.1 z.2)) := by
    simp only [cylindricalKernelRowOn, B]
    congr 1
    funext z
    exact cylindricalKernelRow_eq_adjoint K j z
  refine hasDerivAt_lp_of_finiteMeasure_representatives
    (R := fun u => cylindricalKernelRowOn (J u) j r H)
    (D := fun u => cylindricalKernelRowOn (J' u) j r H) ht hC hB hμ hF hG ?_ ?_ ?_
  · intro u hu z
    simp only [hrow]
    by_cases hz : z ∈ B
    · simp only [indicator_of_mem hz]
      exact A.hasFDerivAt.comp_hasDerivAt u (hDeriv u hu z.1 hz z.2)
    · simp only [indicator_of_notMem hz]
      exact hasDerivAt_const u _
  · intro u hu z
    rw [hrow]
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz]
      change ‖(J' u z.1 z.2).adjoint e‖ ≤ C
      have he : ‖e‖ = 1 := (stdOrthonormalBasis ℝ E).orthonormal.norm_eq_one j
      calc
        _ ≤ ‖(J' u z.1 z.2).adjoint‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖J' u z.1 z.2‖ := by
          rw [he, mul_one]
          exact (ContinuousLinearMap.adjoint (𝕜 := ℝ)).norm_map _
        _ ≤ C := hBound u hu z.1 hz z.2
    · rw [indicator_of_notMem hz, norm_zero]
      exact hC
  · intro u _ z hz
    simp only [hrow, indicator_of_notMem hz, and_self]

/-- Internal. If a pathwise curve is represented at each parameter by the cylindrical Wiener
row on one positive window, its pathwise derivative is the cylindrical integral of the
parameter derivative row. The equality uses the original Wiener process. -/
theorem ae_eq_pathwise_deriv_of_cylindricalKernelRows
    (hW : IsCylindricalWiener 𝓕 P W)
    {L t r H : ℝ} (ht : t ∈ Ioo (0 : ℝ) L)
    {J J' : ℝ → ℝ → Torus2 → E →L[ℝ] E} {C : ℝ} (hC : 0 ≤ C)
    {j : Fin (Module.finrank ℝ E)}
    {F : ℝ → cylindricalIntervalClosure E} {G : cylindricalIntervalClosure E}
    (hF : ∀ u ∈ Ioo (0 : ℝ) L, (F u : Lp E 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (J u) j r H)
    (hG : (G : Lp E 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (J' t) j r H)
    (hDeriv : ∀ u ∈ Ioo (0 : ℝ) L, ∀ s ∈ Ioc r H, ∀ y : Torus2,
      HasDerivAt (fun v => J v s y) (J' u s y) u)
    (hBound : ∀ u ∈ Ioo (0 : ℝ) L, ∀ s ∈ Ioc r H, ∀ y : Torus2, ‖J' u s y‖ ≤ C)
    {V : ℝ → Ω → ℝ} {D : Ω → ℝ}
    (hV : ∀ u ∈ Ioo (0 : ℝ) L, V u =ᵐ[P] hW.cylindricalIntegration (F u))
    (hD : ∀ᵐ ω ∂P, HasDerivAt (fun u => V u ω) (D ω) t) :
    D =ᵐ[P] hW.cylindricalIntegration G := by
  have h := hasDerivAt_cylindricalKernelRowOn ht hC hF hG hDeriv hBound
  have hI : HasDerivAt (fun u => hW.cylindricalIntegration (F u))
      (hW.cylindricalIntegration G) t :=
    hW.hasDerivAt_cylindricalIntegration_of_hasDerivAt h
  exact ae_eq_quadraticMean_deriv_of_pathwise_deriv isOpen_Ioo ht hI hV hD

/-- Internal. Each finite parameter derivative of a smooth positive-window path integral
agrees almost surely with the corresponding differentiated cylindrical Wiener row. -/
theorem exists_ae_iteratedDeriv_inner_noisePathIntegral_eq_row
    (hW : IsCylindricalWiener 𝓕 P W) {L : ℝ} {r H : ℝ≥0} (hr : 0 < r) (hrH : r ≤ H)
    (J : ℕ → ℝ → ℝ → Torus2 → E →L[ℝ] E)
    (hSmooth : ∀ k u, u ∈ Ioo (0 : ℝ) L →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => J k u p.1 (torusProj p.2))
        (Ioi (0 : ℝ) ×ˢ univ))
    (hDeriv : ∀ k u, u ∈ Ioo (0 : ℝ) L →
      ∀ s ∈ Ioc (r : ℝ) (H : ℝ), ∀ y : Torus2,
        HasDerivAt (fun v => J k v s y) (J (k + 1) u s y) u)
    (hBound : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ u ∈ Ioo (0 : ℝ) L, ∀ s ∈ Ioc (r : ℝ) (H : ℝ), ∀ y, ‖J (k + 1) u s y‖ ≤ C)
    (j : Fin (Module.finrank ℝ E))
    (hPath : ∀ ω, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u => inner ℝ (stdOrthonormalBasis ℝ E j) (noisePathIntegral (W ω) (J 0 u) r H))
      (Ioo (0 : ℝ) L)) :
    ∀ k t, t ∈ Ioo (0 : ℝ) L → ∃ G : cylindricalIntervalClosure E,
      ((G : Lp E 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (J k t) j r H) ∧
      (fun ω => iteratedDeriv k (fun u =>
        inner ℝ (stdOrthonormalBasis ℝ E j) (noisePathIntegral (W ω) (J 0 u) r H)) t) =ᵐ[P]
        hW.cylindricalIntegration G := by
  classical
  let V (ω : Ω) (u : ℝ) :=
    inner ℝ (stdOrthonormalBasis ℝ E j) (noisePathIntegral (W ω) (J 0 u) r H)
  have hS : Icc (r : ℝ) (H : ℝ) ⊆ Ioi (0 : ℝ) := fun _ hs =>
    (show 0 < (r : ℝ) by exact_mod_cast hr).trans_le hs.1
  intro k
  induction k with
  | zero =>
    intro t ht
    obtain ⟨G, hG, hAg⟩ := hW.exists_ae_inner_noisePathIntegral_eq_cylindricalIntegration
      (J 0 t) isOpen_Ioi hrH hS (hSmooth 0 t ht) j
    exact ⟨G, hG, by simpa only [iteratedDeriv_zero] using hAg⟩
  | succ k ih =>
    intro t ht
    have hchoose (u : Ioo (0 : ℝ) L) := ih u u.2
    choose F hF hEq using hchoose
    let F' (u : ℝ) : cylindricalIntervalClosure E := if hu : u ∈ Ioo (0 : ℝ) L
      then F ⟨u, hu⟩ else 0
    obtain ⟨G, hG⟩ :=
      exists_cylindricalKernelSlabInput (J (k + 1) t) j hrH hS (hSmooth (k + 1) t ht)
    obtain ⟨C, hC, hB⟩ := hBound k
    refine ⟨G, hG, ae_eq_pathwise_deriv_of_cylindricalKernelRows hW ht hC
      (F := F') (J := J k) (J' := J (k + 1)) (fun u hu => ?_) hG
      (hDeriv k) hB (V := fun u ω => iteratedDeriv k (V ω) u) (fun u hu => ?_) ?_⟩
    · simpa only [F', dite_eq_left hu] using hF ⟨u, hu⟩
    · simpa only [F', dite_eq_left hu] using hEq ⟨u, hu⟩
    · refine ae_of_all _ fun ω => ?_
      have hk : (k : WithTop ℕ∞) < ((⊤ : ℕ∞) : WithTop ℕ∞) :=
        WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)
      have hd := ((hPath ω).differentiableOn_iteratedDerivWithin (m := k)
        hk isOpen_Ioo.uniqueDiffOn t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
      have he : iteratedDeriv k (V ω) =ᶠ[𝓝 t]
          iteratedDerivWithin k (V ω) (Ioo (0 : ℝ) L) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
        exact (iteratedDerivWithin_of_isOpen isOpen_Ioo hx).symm
      rw [iteratedDeriv_succ]
      exact (hd.congr_of_eventuallyEq he).hasDerivAt

/-- Internal. On a compact affine terminal line strictly above the positive cutoff, every
directional derivative of the weighted frozen integral is represented by the differentiated
zero-extended kernel row on the fixed source window. -/
theorem exists_ae_iteratedDeriv_weightedNoisePathIntegral_terminalLine_eq_row
    (hW : IsCylindricalWiener 𝓕 P W) {T : ℝ}
    {A : ℝ → (Torus2 → E) → Torus2 → E} {K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hK : IsFundamentalSolOn A T K) {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0)
    {r : ℝ} (hr : 0 < r) {L t : ℝ} (ht : t ∈ Ioo (0 : ℝ) L)
    (x v : ℝ × (Fin 2 → ℝ))
    (hline : ∀ u ∈ Icc (0 : ℝ) L, (x + u • v).1 ∈ Ioc r T)
    (j : Fin (Module.finrank ℝ E)) (k : ℕ) :
    let p := fun u : ℝ => x + u • v
    let J (u s : ℝ) (y : Torus2) :=
      zeroExtendedLagKernel K a (p u).1 (torusProj (p u).2) s y
    ∃ G : cylindricalIntervalClosure E,
      ((G : Lp E 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (fun s y => iteratedDeriv k (fun u => J u s y) t) j r T) ∧
      (fun ω => iteratedDeriv k (fun u => inner ℝ (stdOrthonormalBasis ℝ E j)
        (noisePathIntegral (W ω) (fun s y => a ((p u).1 - s) •
          K s y (p u).1 (torusProj (p u).2)) r (p u).1)) t) =ᵐ[P]
        hW.cylindricalIntegration G := by
  intro p J
  let X := Fin 2 → ℝ
  let D : Set (ℝ × (ℝ × X)) := Icc 0 L ×ˢ (Ioi 0 ×ˢ univ)
  have htC : t ∈ Icc (0 : ℝ) L := Ioo_subset_Icc_self ht
  have hrT : r < T := (hline t htC).1.trans_le (hline t htC).2
  have hDU : UniqueDiffOn ℝ D :=
    (uniqueDiffOn_Icc (ht.1.trans ht.2)).prod (isOpen_Ioi.uniqueDiffOn.prod uniqueDiffOn_univ)
  have hp : ContDiff ℝ (⊤ : ℕ∞) p := by dsimp [p]; fun_prop
  let lift (q : ℝ × (ℝ × X)) : (ℝ × (ℝ × X)) × X :=
    ((q.2.1, p q.1), q.2.2)
  have hlift : ContDiff ℝ (⊤ : ℕ∞) lift :=
    ((contDiff_fst.comp contDiff_snd).prodMk (hp.comp contDiff_fst)).prodMk
      (contDiff_snd.comp contDiff_snd)
  let F : ℕ → (ℝ × (ℝ × X)) → E →L[ℝ] E :=
    Nat.rec (fun q => J q.1 q.2.1 (torusProj q.2.2))
      (fun _ prev q => fderivWithin ℝ prev D q (1, 0))
  have hF (n : ℕ) : ContDiffOn ℝ (⊤ : ℕ∞) (F n) D := by
    induction n with
    | zero =>
      exact (contDiffOn_zeroExtendedLagKernel hK ha hδ ha₀).comp hlift.contDiffOn
        (fun q hq => ⟨⟨hq.2.1, ⟨(hline q.1 hq.1).2, mem_univ _⟩⟩, mem_univ _⟩)
    | succ n ih =>
      have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fderivWithin ℝ (F n) D) D :=
        ih.fderivWithin hDU (by simp)
      exact (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) (1, 0)).contDiff.comp_contDiffOn
        hd
  have hStep (n : ℕ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) L) {s : ℝ} (hs : 0 < s) (y : X) :
      HasDerivAt (fun w => F n (w, (s, y))) (F (n + 1) (u, (s, y))) u := by
    have hq : (u, (s, y)) ∈ D := ⟨Ioo_subset_Icc_self hu, ⟨hs, mem_univ _⟩⟩
    have hmem : ∀ᶠ w in 𝓝 u, (w, (s, y)) ∈ D := by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with w hw
      exact ⟨Ioo_subset_Icc_self hw, ⟨hs, mem_univ _⟩⟩
    have hι : HasDerivAt (fun w : ℝ => (w, (s, y))) (1, 0) u :=
      (hasDerivAt_id u).prodMk (hasDerivAt_const u (s, y))
    exact (((hF n).differentiableOn (by simp) _ hq).hasFDerivWithinAt).comp_hasDerivAt u hι hmem
  let R (n : ℕ) (u s : ℝ) (y : Torus2) := iteratedDeriv n (fun w => J w s y) u
  have hR (n : ℕ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) L) {s : ℝ} (hs : 0 < s) (y : X) :
      F n (u, (s, y)) = R n u s (torusProj y) := by
    induction n generalizing u with
    | zero => simp only [R, iteratedDeriv_zero]; rfl
    | succ n ih =>
      have he : (fun w => R n w s (torusProj y)) =ᶠ[𝓝 u] fun w => F n (w, (s, y)) := by
        filter_upwards [Ioo_mem_nhds hu.1 hu.2] with w hw
        exact (ih hw).symm
      have hd := ((hStep n hu hs y).congr_of_eventuallyEq he).deriv.symm
      simpa only [R, iteratedDeriv_succ] using hd
  have hRsmooth (n : ℕ) (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) L) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × X => R n u q.1 (torusProj q.2))
        (Ioi (0 : ℝ) ×ˢ univ) :=
    ((hF n).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ hq => ⟨Ioo_subset_Icc_self hu, hq⟩)).congr fun q hq => (hR n hu hq.1 q.2).symm
  have hRderiv (n : ℕ) (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) L)
      (s : ℝ) (hs : s ∈ Ioc r T) (y : Torus2) :
      HasDerivAt (fun w => R n w s y) (R (n + 1) u s y) u := by
    obtain ⟨y, rfl⟩ := torusProj_surjective y
    have hs₀ := hr.trans hs.1
    have he : (fun w => R n w s (torusProj y)) =ᶠ[𝓝 u] fun w => F n (w, (s, y)) := by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with w hw
      exact (hR n hw hs₀ y).symm
    simpa only [hR (n + 1) hu hs₀ y] using (hStep n hu hs₀ y).congr_of_eventuallyEq he
  let B : Set X := Icc 0 (fun _ => 2 * Real.pi)
  have hrep (y : Torus2) : ∃ ξ ∈ B, torusProj ξ = y := by
    have h (i : Fin 2) : ∃ w ∈ Icc (0 : ℝ) (2 * Real.pi),
        (w : AddCircle (2 * Real.pi)) = y i := by
      have hh : y i ∈ ((↑) : ℝ → AddCircle (2 * Real.pi)) '' Icc 0 (0 + 2 * Real.pi) := by
        rw [AddCircle.coe_image_Icc_eq]
        exact mem_univ _
      simpa only [zero_add, mem_image] using hh
    choose ξ hξ he using h
    exact ⟨ξ, ⟨fun i => (hξ i).1, fun i => (hξ i).2⟩, funext he⟩
  have hBound (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ u ∈ Ioo (0 : ℝ) L, ∀ s ∈ Ioc r T, ∀ y, ‖R (n + 1) u s y‖ ≤ C := by
    let C₀ : Set (ℝ × (ℝ × X)) := Icc 0 L ×ˢ (Icc r T ×ˢ B)
    have hC₀ : IsCompact C₀ := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    obtain ⟨C, hC⟩ := hC₀.exists_bound_of_continuousOn ((hF (n + 1)).continuousOn.mono
      (fun _ hq => ⟨hq.1, ⟨hr.trans_le hq.2.1.1, mem_univ _⟩⟩))
    refine ⟨max C 0, le_max_right _ _, fun u hu s hs y => ?_⟩
    obtain ⟨y, hy, rfl⟩ := hrep y
    rw [← hR (n + 1) hu (hr.trans hs.1) y]
    exact (hC (u, (s, y)) ⟨Ioo_subset_Icc_self hu, ⟨⟨hs.1.le, hs.2⟩, hy⟩⟩).trans
      (le_max_left _ _)
  have hRaw (ω : Ω) (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) L) :
      noisePathIntegral (W ω) (fun s y =>
        a ((p u).1 - s) • K s y (p u).1 (torusProj (p u).2)) r (p u).1 =
        noisePathIntegral (W ω) (J u) r T := by
    have hp' := hline u (Ioo_subset_Icc_self hu)
    rw [noisePathIntegral_eq_of_zero_upper_strip (W ω) (J u) hp'.1.le hp'.2
      (fun s hs _ => ite_eq_right (not_lt_of_ge hs.1))]
    refine noisePathIntegral_congr_of_eqOn_Icc (W ω) hp'.1.le fun s hs => ?_
    funext y
    rcases hs.2.lt_or_eq with h | h
    · exact (ite_eq_left h).symm
    · rw [h]
      simp [J, zeroExtendedLagKernel, ha₀ 0 ⟨le_rfl, hδ.le⟩]
  have hPath (ω : Ω) : ContDiffOn ℝ (⊤ : ℕ∞) (fun u =>
      inner ℝ (stdOrthonormalBasis ℝ E j) (noisePathIntegral (W ω) (R 0 u) r T))
      (Ioo (0 : ℝ) L) := by
    have hh := contDiffOn_weightedNoisePathIntegral_cutoff hW ω hK ha hδ ha₀ hr hrT
    refine ((innerSL ℝ (stdOrthonormalBasis ℝ E j)).contDiff.comp_contDiffOn
      (hh.comp hp.contDiffOn (fun u hu => ⟨hline u (Ioo_subset_Icc_self hu), mem_univ _⟩))).congr ?_
    intro u hu
    change inner ℝ (stdOrthonormalBasis ℝ E j) (noisePathIntegral (W ω) (J u) r T) =
      inner ℝ (stdOrthonormalBasis ℝ E j) (noisePathIntegral (W ω) (fun s y =>
        a ((p u).1 - s) • K s y (p u).1 (torusProj (p u).2)) r (p u).1)
    rw [hRaw ω u hu]
  let r₀ : ℝ≥0 := ⟨r, hr.le⟩
  let T₀ : ℝ≥0 := ⟨T, hr.le.trans hrT.le⟩
  obtain ⟨G, hG, he⟩ := exists_ae_iteratedDeriv_inner_noisePathIntegral_eq_row hW
    (r := r₀) (H := T₀) hr hrT.le R hRsmooth hRderiv hBound j hPath k t ht
  refine ⟨G, hG, ?_⟩
  filter_upwards [he] with ω hω
  refine (Filter.EventuallyEq.iteratedDeriv_eq k ?_).trans hω
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
  rw [hRaw ω u hu]
  rfl

end PositiveWindow

section SourceCutoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E}

/-- Internal. The one-dimensional Gaussian maximal estimate on a rescaled source-cutoff
interval has a square-root bound with a constant independent of the interval length. -/
theorem exists_eLpNorm_iSup_sourceCutoff_le_sqrt
    (hW : IsCylindricalWiener 𝓕 P W) {C : ℝ} (hC : 0 ≤ C) :
    ∃ B : ℝ≥0, ∀ {T : ℝ} (hT : 0 ≤ T)
      (F : Icc (0 : ℝ) T → Fin (Module.finrank ℝ E) → cylindricalIntervalClosure E)
      (V : Icc (0 : ℝ) T → Ω → E),
      (∀ᵐ ω ∂P, Continuous (fun r => V r ω)) →
      (∀ r, V r =ᵐ[P] hW.cylindricalVectorIntegral (F r)) →
      (∀ r s, Real.sqrt (∑ j, ‖F r j - F s j‖ ^ 2) ≤ C * dist r s ^ (1 / 2 : ℝ)) →
      ∀ ε : ℝ, ∀ (hε : ε ∈ Icc (0 : ℝ) T),
      let embed : Icc (0 : ℝ) ε → Icc (0 : ℝ) T := inclusion (Icc_subset_Icc_right hε.2)
      let Q := fun ω => ⨆ r : Icc (0 : ℝ) ε, ‖V (embed r) ω - V ⟨0, le_rfl, hT⟩ ω‖ₑ
      AEStronglyMeasurable Q P ∧ eLpNorm Q 2 P ≤ (B : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt ε) := by
  let M : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (1 / 4 : ℝ) *
    (1 - (2 : ℝ≥0∞) ^ ((1 / 4 : ℝ) - 1 / 2))⁻¹
  have hM : M ≠ ∞ := by
    have hlt : (2 : ℝ≥0∞) ^ ((1 / 4 : ℝ) - 1 / 2) < 1 :=
      ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    exact ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by simp)).ne
      (ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2 hlt).ne')
  let B : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt 6 * C) * M
  have hB : B ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM
  refine ⟨B.toNNReal, ?_⟩
  intro T hT F V hc he hrow ε hε
  let embed : Icc (0 : ℝ) ε → Icc (0 : ℝ) T := inclusion (Icc_subset_Icc_right hε.2)
  let a : Fin 1 → unitInterval := fun _ => ⟨0, le_rfl, zero_le_one⟩
  let scale (x : Fin 1 → unitInterval) : Icc (0 : ℝ) ε :=
    ⟨ε * (x 0 : ℝ), mul_nonneg hε.1 (x 0).2.1, mul_le_of_le_one_right hε.1 (x 0).2.2⟩
  let s (x : Fin 1 → unitInterval) := embed (scale x)
  have hs : Continuous s :=
    ((continuous_subtype_val.comp (continuous_apply 0)).const_mul ε).subtype_mk _
  have haa : s a = ⟨0, le_rfl, hT⟩ := Subtype.ext (mul_zero ε)
  have hLip (x y : Fin 1 → unitInterval) : dist (s x) (s y) ≤ ε * dist x y := by
    change dist (ε * (x 0 : ℝ)) (ε * (y 0 : ℝ)) ≤ _
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hε.1]
    exact mul_le_mul_of_nonneg_left (dist_le_pi_dist x y 0) hε.1
  have hr (x y : Fin 1 → unitInterval) :
      Real.sqrt (∑ j, ‖F (s x) j - F (s y) j‖ ^ 2) ≤
        (C * Real.sqrt ε) * dist x y ^ (1 / 2 : ℝ) := by
    calc
      _ ≤ C * dist (s x) (s y) ^ (1 / 2 : ℝ) := hrow _ _
      _ ≤ C * (ε * dist x y) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (hLip x y) (by norm_num)) hC
      _ = _ := by
        rw [Real.mul_rpow hε.1 dist_nonneg, ← Real.sqrt_eq_rpow, mul_assoc]
  obtain ⟨hm, hb₄⟩ :=
    hW.eLpNorm_iSup_unitBox_cylindricalVectorIntegral_sub_le 1 (F ∘ s) a (V ∘ s)
      (hc.mono fun ω hω => hω.comp hs) (fun x => he (s x))
      (p := 4) (γ := 1 / 2) (by norm_num) (by norm_num)
      (mul_nonneg hC (Real.sqrt_nonneg _)) hr
  have hsurj : Function.Surjective scale := by
    intro u
    rcases hε.1.eq_or_lt with hzero | hpos
    · refine ⟨a, Subtype.ext ?_⟩
      have hu : (u : ℝ) = 0 := le_antisymm (u.2.2.trans hzero.ge) u.2.1
      simp [scale, a, hu]
    · let w : unitInterval := ⟨u / ε, div_nonneg u.2.1 hpos.le,
        (div_le_iff₀ hpos).2 (by simpa only [one_mul] using u.2.2)⟩
      refine ⟨fun _ => w, Subtype.ext ?_⟩
      change ε * ((u : ℝ) / ε) = u
      rw [mul_comm, div_mul_cancel₀ _ hpos.ne']
  have hEq : (fun ω => ⨆ r : Icc (0 : ℝ) ε, ‖V (embed r) ω - V ⟨0, le_rfl, hT⟩ ω‖ₑ) =
      fun ω => ⨆ x : Fin 1 → unitInterval, ‖V (s x) ω - V (s a) ω‖ₑ := by
    funext ω
    rw [haa]
    apply le_antisymm
    · refine iSup_le fun r => ?_
      obtain ⟨x, rfl⟩ := hsurj r
      exact le_iSup (fun x => ‖V (s x) ω - V ⟨0, le_rfl, hT⟩ ω‖ₑ) x
    · exact iSup_le fun x => le_iSup
        (fun r : Icc (0 : ℝ) ε => ‖V (embed r) ω - V ⟨0, le_rfl, hT⟩ ω‖ₑ) (scale x)
  let Q (ω : Ω) := ⨆ r : Icc (0 : ℝ) ε, ‖V (embed r) ω - V ⟨0, le_rfl, hT⟩ ω‖ₑ
  change AEStronglyMeasurable Q P ∧
    eLpNorm Q 2 P ≤ (B.toNNReal : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt ε)
  rw [show Q = _ from hEq, ENNReal.coe_toNNReal hB]
  refine ⟨hm, (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num :
    (2 : ℝ≥0∞) ≤ ENNReal.ofReal 4)).trans (hb₄.trans_eq ?_)⟩
  rw [show (4 + 2 : ℝ) = 6 by norm_num, ← mul_assoc (Real.sqrt 6) C]
  rw [ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) hC)]
  simp only [B, M, Nat.cast_one]
  ac_rfl

end SourceCutoff

section IntegratedCutoffs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem lintegral_iSup_integrated_sq_le
    {Z I J : Type*} [MeasurableSpace Z] {ν : Measure Z} [IsFiniteMeasure ν]
    [Countable I] [Fintype J] (U : J → I → Z → Ω → E)
    (hU : ∀ j i, Measurable (fun p : Ω × Z => U j i p.2 p.1))
    {C : ℝ≥0∞} (hC : ∀ j z, (∫⁻ ω, ⨆ i, ‖U j i z ω‖ₑ ^ 2 ∂P) ≤ C) :
    (∫⁻ ω, ⨆ i, ∑ j, ∫⁻ z, ‖U j i z ω‖ₑ ^ 2 ∂ν ∂P) ≤
      (Fintype.card J : ℝ≥0∞) * (ν univ * C) := by
  let M (j : J) (p : Ω × Z) := ⨆ i, ‖U j i p.2 p.1‖ₑ ^ 2
  have hM (j : J) : Measurable (M j) :=
    Measurable.iSup fun i => (hU j i).enorm.pow_const 2
  calc
    _ ≤ ∫⁻ ω, ∑ j, ∫⁻ z, M j (ω, z) ∂ν ∂P := by
      apply lintegral_mono
      intro ω
      exact iSup_le fun i => Finset.sum_le_sum fun j _ =>
        lintegral_mono fun z => le_iSup (fun i => ‖U j i z ω‖ₑ ^ 2) i
    _ = ∑ j, ∫⁻ ω, ∫⁻ z, M j (ω, z) ∂ν ∂P :=
      lintegral_finsetSum Finset.univ fun j _ => (hM j).lintegral_prod_right'
    _ = ∑ j, ∫⁻ z, ∫⁻ ω, M j (ω, z) ∂P ∂ν := by
      refine Finset.sum_congr rfl fun j _ => ?_
      exact lintegral_lintegral_swap (f := fun ω z => M j (ω, z)) (hM j).aemeasurable
    _ ≤ ∑ _j : J, ν univ * C := by
      refine Finset.sum_le_sum fun j _ => ?_
      simpa only [lintegral_const, mul_comm] using
        (lintegral_mono (μ := ν) (fun z => hC j z))
    _ = _ := by simp [nsmul_eq_mul]

/-- Internal. A uniform covariance modulus in source time gives an integrated maximal bound
for a finite family of jets with jointly measurable terminal representatives. The maximum
is over any countable family of cutoffs in the short source interval. -/
theorem exists_lintegral_iSup_sourceCutoff_terminalJet_sq_le
    (hW : IsCylindricalWiener 𝓕 P W) {C : ℝ} (hC : 0 ≤ C) :
    ∃ B : ℝ≥0, ∀ {T : ℝ} (hT : 0 ≤ T) {Z J I : Type*}
      [MeasurableSpace Z] (ν : Measure Z) [IsFiniteMeasure ν] [Fintype J] [Countable I]
      (F : J → Z → Icc (0 : ℝ) T → Fin (Module.finrank ℝ E) → cylindricalIntervalClosure E)
      (V : J → Z → Icc (0 : ℝ) T → Ω → E),
      (∀ j r, Measurable (fun p : Z × Ω => V j p.1 r p.2)) →
      (∀ j z, ∀ᵐ ω ∂P, Continuous (fun r => V j z r ω)) →
      (∀ j z r, V j z r =ᵐ[P] hW.cylindricalVectorIntegral (F j z r)) →
      (∀ j z r s, Real.sqrt (∑ l, ‖F j z r l - F j z s l‖ ^ 2) ≤
        C * dist r s ^ (1 / 2 : ℝ)) →
      ∀ ε : ℝ, ∀ (hε : ε ∈ Icc (0 : ℝ) T), ∀ q : I → Icc (0 : ℝ) ε,
      let e : Icc (0 : ℝ) ε → Icc (0 : ℝ) T := inclusion (Icc_subset_Icc_right hε.2)
      (∫⁻ ω, ⨆ i, ∑ j, ∫⁻ z,
        ‖V j z (e (q i)) ω - V j z ⟨0, le_rfl, hT⟩ ω‖ₑ ^ 2 ∂ν ∂P) ≤
        (Fintype.card J : ℝ≥0∞) * (ν univ * ((B : ℝ≥0∞) ^ 2 * ENNReal.ofReal ε)) := by
  obtain ⟨B, hB⟩ := exists_eLpNorm_iSup_sourceCutoff_le_sqrt hW hC
  refine ⟨B, ?_⟩
  intro T hT Z J I _ ν _ _ _ F V hm hc he hr ε hε q
  let e : Icc (0 : ℝ) ε → Icc (0 : ℝ) T := inclusion (Icc_subset_Icc_right hε.2)
  let U (j : J) (i : I) (z : Z) (ω : Ω) :=
    V j z (e (q i)) ω - V j z ⟨0, le_rfl, hT⟩ ω
  refine lintegral_iSup_integrated_sq_le U (fun j i => ?_) fun j z => ?_
  · exact ((hm j (e (q i))).sub (hm j ⟨0, le_rfl, hT⟩)).comp measurable_swap
  · let Q (ω : Ω) := ⨆ r : Icc (0 : ℝ) ε, ‖V j z (e r) ω - V j z ⟨0, le_rfl, hT⟩ ω‖ₑ
    obtain ⟨hQm, hQ⟩ := hB hT (F j z) (V j z) (hc j z) (he j z) (hr j z) ε hε
    have hs : (∫⁻ ω, Q ω ^ (2 : ℕ) ∂P) = eLpNorm Q 2 P ^ (2 : ℕ) := by
      simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, enorm_eq_self,
        ENNReal.rpow_two] using
          (eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hQm).symm
    calc
      _ ≤ ∫⁻ ω, Q ω ^ (2 : ℕ) ∂P := lintegral_mono fun ω =>
        iSup_le fun i => pow_le_pow_left' (le_iSup (fun r : Icc (0 : ℝ) ε =>
          ‖V j z (e r) ω - V j z ⟨0, le_rfl, hT⟩ ω‖ₑ) (q i)) 2
      _ = eLpNorm Q 2 P ^ (2 : ℕ) := hs
      _ ≤ ((B : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt ε)) ^ (2 : ℕ) :=
        pow_le_pow_left' hQ 2
      _ = _ := by rw [mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hε.1]

end IntegratedCutoffs

section WeightedJets

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem exists_bound_lagWeight_terminalJets {T c : ℝ}
    {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (i : ℕ) :
    ∃ M : ℝ, ∀ (s : ℝ), 0 ≤ s → ∀ z : ℝ × (Fin 2 → ℝ), z.1 ∈ Ioc c T → s ≤ z.1 →
      z.2 ∈ Icc 0 (fun _ => 2 * Real.pi) →
      ‖iteratedFDerivWithin ℝ i (fun z : ℝ × (Fin 2 → ℝ) => a (z.1 - s))
        (Ioc c T ×ˢ univ) z‖ ≤ M := by
  let X := ℝ × (Fin 2 → ℝ)
  let a₀ (z : X) := a z.1
  let B : Set (Fin 2 → ℝ) := Icc 0 (fun _ => 2 * Real.pi)
  have ha₀c : ContDiff ℝ (⊤ : ℕ∞) a₀ := ha.comp contDiff_fst
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0 : Fin 2 → ℝ))
    (b := fun _ => 2 * Real.pi))).exists_bound_of_continuousOn
      (ha₀c.continuous_iteratedFDeriv (m := i) (by simp)).continuousOn
  refine ⟨M, fun s hs z hz hsz hzB => ?_⟩
  have hf : ContDiff ℝ (⊤ : ℕ∞) (fun z : X => a (z.1 - s)) :=
    ha.comp (contDiff_fst.sub contDiff_const)
  have hQ := (uniqueDiffOn_Ioc c T).prod (uniqueDiffOn_univ (𝕜 := ℝ) (E := Fin 2 → ℝ))
  have hz' : z + (-s, 0) ∈ Icc (0 : ℝ) T ×ˢ B :=
    ⟨⟨by simpa only [Prod.fst_add, ← sub_eq_add_neg] using sub_nonneg.mpr hsz,
      by simpa only [Prod.fst_add, ← sub_eq_add_neg] using (sub_le_self z.1 hs).trans hz.2⟩,
      by simpa only [Prod.snd_add, add_zero] using hzB⟩
  have hEq : (fun z : X => a (z.1 - s)) = fun z : X => a₀ (z + (-s, 0)) := by
    funext w
    exact congrArg a (sub_eq_add_neg w.1 s)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hQ (hf.contDiffAt.of_le (by simp))
    ⟨hz, mem_univ _⟩, hEq, iteratedFDeriv_comp_add_right]
  exact hM _ hz'

/-- Internal. The semigroup split and the bounded incoming kernel give a uniform early-source
bound for every terminal jet after multiplication by a smooth lag weight. -/
theorem exists_bound_earlyWeightedKernel_terminalJets
    {T : ℝ} {A : ℝ → (Torus2 → E) → Torus2 → E}
    {K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hK : IsFundamentalSolOn A T K)
    (hComp : ∀ {s r t : ℝ}, 0 < s → s < r → r < t → t ≤ T → ∀ y x,
      K s y t x = ∫ w, (K r w t x).comp (K s y r w))
    (hBound : ∀ b ∈ Ioc (0 : ℝ) T, ∀ δ > 0, ∃ M : ℝ,
      ∀ {s t : ℝ}, 0 < s → t ∈ Icc b T → δ ≤ t - s →
        ∀ x y : Torus2, ‖K s y t x‖ ≤ M)
    {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {c b : ℝ} (hc : 0 < c) (hcb : c < b) (hb : b ≤ T) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Ioc (0 : ℝ) (c / 2), ∀ y : Torus2,
      ∀ z : ℝ × (Fin 2 → ℝ), z ∈ Icc b T ×ˢ Icc 0 (fun _ => 2 * Real.pi) →
        ‖iteratedFDerivWithin ℝ k (fun z : ℝ × (Fin 2 → ℝ) =>
          zeroExtendedLagKernel K a z.1 (torusProj z.2) s y) (Ioc c T ×ˢ univ) z‖ ≤ M := by
  let X := ℝ × (Fin 2 → ℝ)
  let Q : Set X := Ioc c T ×ˢ univ
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Ioc c T).prod uniqueDiffOn_univ
  have hka (i : ℕ) := exists_bound_lagWeight_terminalJets (T := T) (c := c) ha i
  choose M₁ hM₁ using hka
  have hkb (i : ℕ) := exists_bound_earlyKernel_terminalJets hK hComp hBound hc hcb hb i
  choose M₂ hM₂ using hkb
  refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * max (M₁ i) 0 * max (M₂ (k - i)) 0,
    Finset.sum_nonneg fun _ _ => by positivity, fun s hs y z hz => ?_⟩
  let f (z : X) := a (z.1 - s)
  let g (z : X) := K s y z.1 (torusProj z.2)
  have hsC : s < c := hs.2.trans_lt (half_lt_self hc)
  have hzQ : z ∈ Q := ⟨⟨hcb.trans_le hz.1.1, hz.1.2⟩, mem_univ _⟩
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := ha.comp (contDiff_fst.sub contDiff_const)
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) g Q := by
    obtain ⟨y, rfl⟩ := torusProj_surjective y
    exact hK.1.comp ((contDiff_const.prodMk (contDiff_const.prodMk
      (contDiff_id : ContDiff ℝ (⊤ : ℕ∞) (id : X → X)))).contDiffOn)
      (fun z hz => ⟨hs.1, hsC.trans hz.1.1, hz.1.2⟩)
  have hEq : EqOn (fun z : X => zeroExtendedLagKernel K a z.1 (torusProj z.2) s y)
      (fun z => f z • g z) Q := by
    intro z hz
    have hsz : s < z.1 := hsC.trans hz.1.1
    exact ite_eq_left hsz
  rw [iteratedFDerivWithin_congr hEq hzQ k]
  refine (norm_iteratedFDerivWithin_smul_le hf.contDiffOn hg hQ hzQ (by simp)).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  have hfa : ‖iteratedFDerivWithin ℝ i f Q z‖ ≤ max (M₁ i) 0 :=
    (hM₁ i s hs.1.le z hzQ.1 (hsC.trans hzQ.1.1).le hz.2).trans (le_max_left _ _)
  have hgb : ‖iteratedFDerivWithin ℝ (k - i) g Q z‖ ≤ max (M₂ (k - i)) 0 :=
    (hM₂ (k - i) s hs y z hz).trans (le_max_left _ _)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hfa (by positivity)) hgb (norm_nonneg _)
    (mul_nonneg (by positivity) (le_max_right _ _))

/-- Internal. Early-source terminal jets of the weighted kernel have a common Lipschitz
constant on the compact lifted slab. The bound uses one additional outgoing terminal jet. -/
theorem exists_lipschitzOnWith_earlyWeightedKernel_terminalJets
    {T : ℝ} {A : ℝ → (Torus2 → E) → Torus2 → E}
    {K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hK : IsFundamentalSolOn A T K)
    (hComp : ∀ {s r t : ℝ}, 0 < s → s < r → r < t → t ≤ T → ∀ y x,
      K s y t x = ∫ w, (K r w t x).comp (K s y r w))
    (hBound : ∀ b ∈ Ioc (0 : ℝ) T, ∀ δ > 0, ∃ M : ℝ,
      ∀ {s t : ℝ}, 0 < s → t ∈ Icc b T → δ ≤ t - s →
        ∀ x y : Torus2, ‖K s y t x‖ ≤ M)
    {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0)
    {c b : ℝ} (hc : 0 < c) (hcb : c < b) (hb : b ≤ T) (k : ℕ) :
    ∃ M : ℝ≥0, ∀ s ∈ Ioc (0 : ℝ) (c / 2), ∀ y : Torus2,
      LipschitzOnWith M
        (iteratedFDerivWithin ℝ k (fun z : ℝ × (Fin 2 → ℝ) =>
          zeroExtendedLagKernel K a z.1 (torusProj z.2) s y) (Ioc c T ×ˢ univ))
        (Icc b T ×ˢ Icc 0 (fun _ => 2 * Real.pi)) := by
  obtain ⟨M, hM, hjet⟩ :=
    exists_bound_earlyWeightedKernel_terminalJets hK hComp hBound ha hc hcb hb (k + 1)
  refine ⟨⟨M, hM⟩, fun s hs y => ?_⟩
  let X := ℝ × (Fin 2 → ℝ)
  let Q : Set X := Ioc c T ×ˢ univ
  let B : Set X := Icc b T ×ˢ Icc 0 (fun _ => 2 * Real.pi)
  let J (z : X) := zeroExtendedLagKernel K a z.1 (torusProj z.2) s y
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Ioc c T).prod uniqueDiffOn_univ
  have hBQ : B ⊆ Q := fun _ z => ⟨⟨hcb.trans_le z.1.1, z.1.2⟩, mem_univ _⟩
  have hB : Convex ℝ B := (convex_Icc _ _).prod (convex_Icc _ _)
  have hJ : ContDiffOn ℝ (⊤ : ℕ∞) J Q := by
    obtain ⟨y, rfl⟩ := torusProj_surjective y
    have hi : ContDiff ℝ (⊤ : ℕ∞) (fun z : X => ((s, z), y)) :=
      (contDiff_const.prodMk contDiff_id).prodMk contDiff_const
    exact (contDiffOn_zeroExtendedLagKernel hK ha hδ ha₀).comp hi.contDiffOn
      (fun _ z => ⟨⟨hs.1, ⟨z.1.2, mem_univ _⟩⟩, mem_univ _⟩)
  have hk : (k : WithTop ℕ∞) < ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)
  have hdiff := hJ.differentiableOn_iteratedFDerivWithin hk hQ
  refine hB.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
    (fun z hz => (hdiff z (hBQ hz)).hasFDerivWithinAt.mono hBQ) fun z hz => ?_
  change ‖fderivWithin ℝ (iteratedFDerivWithin ℝ k J Q) Q z‖ ≤ M
  rw [norm_fderivWithin_iteratedFDerivWithin]
  exact hjet s hs y z hz

end WeightedJets

end YangMillsGlobal.Proofs

end
