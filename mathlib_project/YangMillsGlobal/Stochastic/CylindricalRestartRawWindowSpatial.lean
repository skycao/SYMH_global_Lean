/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalRestartRawWindowContinuity

import YangMillsGlobal.YMFlow.TorusCalculus
import Mathlib.Topology.Separation.Hausdorff

/-! # Spatial continuity of the actual regularized restart integral -/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology Interval

namespace YangMillsGlobal

private abbrev RestartSpaceLift := Fin 2 → ℝ

private theorem exists_restart_periodCube_rep (y : Torus2) :
    ∃ ξ : RestartSpaceLift,
      ξ ∈ Icc (0 : RestartSpaceLift) (fun _ => 2 * Real.pi) ∧ torusProj ξ = y := by
  have h (i : Fin 2) : ∃ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      (t : AddCircle (2 * Real.pi)) = (y i : AddCircle (2 * Real.pi)) := by
    have hi : (y i : AddCircle (2 * Real.pi)) ∈
        ((↑) : ℝ → AddCircle (2 * Real.pi)) '' Icc (0 : ℝ) (0 + 2 * Real.pi) := by
      rw [AddCircle.coe_image_Icc_eq]
      exact mem_univ _
    simpa only [zero_add, Set.mem_image] using hi
  choose ξ hξ hξ' using h
  exact ⟨ξ, ⟨fun i => (hξ i).1, fun i => (hξ i).2⟩, funext fun i => hξ' i⟩

section RestartSpatial

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}

/-- For each fixed path, the actual regularized restart integral is jointly
continuous in the cutoff, terminal time, and torus evaluation point. -/
theorem IsCylindricalWiener.continuousOn_noisePathIntegral_regularizedRestart_spatial
    (hW : IsCylindricalWiener 𝓕 P W) (ω : Ω)
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (_hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀T : r₀ ≤ T) :
    let A : Set (ℝ × ℝ) := {p | r₀ ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T}
    Continuous fun z : A × Torus2 =>
      noisePathIntegral (W ω)
        (regularizedCovariantHeatKernel q ρ ε z.1.1.2 z.2) z.1.1.1 z.1.1.2 := by
  classical
  intro A
  let C : Set RestartSpaceLift := Icc (0 : RestartSpaceLift) (fun _ => 2 * Real.pi)
  let H := ℝ × (ℝ × RestartSpaceLift)
  let D : Set H := Ioi (0 : ℝ) ×ˢ (Iic T ×ˢ (univ : Set RestartSpaceLift))
  let S₀ : Set H := Icc r₀ T ×ˢ (Icc (0 : ℝ) T ×ˢ C)
  let G (p : H) : Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤 :=
    restartZeroExtendedRegularizedKernel q ρ ε p.2.1 (torusProj p.2.2) p.1
  let Gs (p : H) : Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤 :=
    torusTimeDeriv (restartZeroExtendedRegularizedKernel q ρ ε p.2.1 (torusProj p.2.2)) p.1
  have hD : UniqueDiffOn ℝ D :=
    isOpen_Ioi.uniqueDiffOn.prod ((uniqueDiffOn_Iic T).prod uniqueDiffOn_univ)
  have hS₀ : IsCompact S₀ :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hS₀D : S₀ ⊆ D := by
    rintro ⟨s, bx⟩ ⟨hs, hbx⟩
    exact ⟨hr₀.trans_le hs.1, ⟨hbx.1.2, mem_univ _⟩⟩
  have hG : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : H × (Fin 2 → ℝ) => G p.1 (torusProj p.2)) (D ×ˢ univ) := by
    simpa only [G] using contDiffOn_restartZeroExtendedRegularizedKernel_spatial hq hρ hε
  have hGs : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : H × (Fin 2 → ℝ) => Gs p.1 (torusProj p.2)) (D ×ˢ univ) := by
    simpa only [Gs] using
      contDiffOn_torusTimeDeriv_restartZeroExtendedRegularizedKernel_spatial hq hρ hε
  let rr : ℝ≥0 := ⟨r₀, le_of_lt hr₀⟩
  let tt : ℝ≥0 := ⟨T, hT.le⟩
  have hPairG := hW.continuousOn_pairKernel_varying_general_param (W := W) ω G
    (D := D) hD (r := rr) (t := tt) hS₀ hS₀D hG
  have hPairGs := hW.continuousOn_pairKernel_varying_general_param (W := W) ω Gs
    (D := D) hD (r := rr) (t := tt) hS₀ hS₀D hGs
  let diag (p : H) : ℝ × H := (p.1, p)
  have hdiag : Continuous diag := continuous_fst.prodMk continuous_id
  let lowerPair (p : H) := pairKernel (W ω p.1) (G p)
  let derivPair (p : H) := pairKernel (W ω p.1) (Gs p)
  have hLowerPair : ContinuousOn lowerPair S₀ := by
    change ContinuousOn (fun p : H => pairKernel (W ω (diag p).1) (G (diag p).2)) S₀
    exact hPairG.comp hdiag.continuousOn (by
      intro p hp
      change (r₀ ≤ p.1 ∧ p.1 ≤ T) ∧ p ∈ S₀
      exact ⟨hp.1, hp⟩)
  have hDerivPair : ContinuousOn derivPair S₀ := by
    change ContinuousOn (fun p : H => pairKernel (W ω (diag p).1) (Gs (diag p).2)) S₀
    exact hPairGs.comp hdiag.continuousOn (by
      intro p hp
      change (r₀ ≤ p.1 ∧ p.1 ≤ T) ∧ p ∈ S₀
      exact ⟨hp.1, hp⟩)
  let cS (s : ℝ) := max r₀ (min s T)
  let cB (b : ℝ) := max 0 (min b T)
  let cX (x : RestartSpaceLift) := fun i => max 0 (min (x i) (2 * Real.pi))
  let clamp (p : H) := (cS p.1, (cB p.2.1, cX p.2.2))
  have hcS : Continuous cS := continuous_const.max (continuous_id.min continuous_const)
  have hcB : Continuous cB := continuous_const.max (continuous_id.min continuous_const)
  have hcX : Continuous cX := by fun_prop
  have hclamp : Continuous clamp := by
    exact (hcS.comp continuous_fst).prodMk
      ((hcB.comp (continuous_fst.comp continuous_snd)).prodMk
        (hcX.comp (continuous_snd.comp continuous_snd)))
  have hcS_mem (s : ℝ) : cS s ∈ Icc r₀ T := by
    exact ⟨le_max_left _ _, max_le hr₀T (min_le_right _ _)⟩
  have hcB_mem (b : ℝ) : cB b ∈ Icc (0 : ℝ) T := by
    exact ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩
  have hcX_mem (x : RestartSpaceLift) : cX x ∈ C := by
    constructor
    · intro i
      exact le_max_left _ _
    · intro i
      exact max_le (by positivity) (min_le_right _ _)
  have hclamp_mem (p : H) : clamp p ∈ S₀ :=
    ⟨hcS_mem _, ⟨hcB_mem _, hcX_mem _⟩⟩
  let dbar (p : H) := derivPair (clamp p)
  have hdbar : Continuous dbar := by
    exact hDerivPair.comp_continuous hclamp fun p => hclamp_mem p
  have hcS_id {s : ℝ} (hs : s ∈ Icc r₀ T) : cS s = s := by
    dsimp [cS]
    rw [min_eq_left hs.2, max_eq_right hs.1]
  have hcB_id {b : ℝ} (hb : b ∈ Icc (0 : ℝ) T) : cB b = b := by
    dsimp [cB]
    rw [min_eq_left hb.2, max_eq_right hb.1]
  have hcX_id {x : RestartSpaceLift} (hx : x ∈ C) : cX x = x := by
    funext i
    dsimp [cX]
    rw [min_eq_left (hx.2 i)]
    exact max_eq_right (hx.1 i)
  have hdbar_eq {p : H} (hp : p ∈ S₀) : dbar p = derivPair p := by
    dsimp [dbar, clamp]
    rw [hcS_id hp.1, hcB_id hp.2.1, hcX_id hp.2.2]
  obtain ⟨M₀, hM₀⟩ := (hS₀.image_of_continuousOn hDerivPair).isBounded.exists_norm_le
  let M := max M₀ 0
  have hMnonneg : 0 ≤ M := le_max_right _ _
  have hM (p : H) (hp : p ∈ S₀) : ‖derivPair p‖ ≤ M :=
    (hM₀ _ ⟨p, hp, rfl⟩).trans (le_max_left _ _)
  let cutIntegrand (p : H) (s : ℝ) := (Iic p.1).indicator (fun u => dbar (u, p.2)) s
  let primitive (p : H) := ∫ s in r₀..T, cutIntegrand p s
  have hmeas (p : H) :
      AEStronglyMeasurable (cutIntegrand p) (volume.restrict (Ι r₀ T)) := by
    have hc : Continuous (fun s : ℝ => dbar (s, p.2)) :=
      hdbar.comp (continuous_id.prodMk continuous_const)
    change AEStronglyMeasurable ((Iic p.1).indicator (fun s => dbar (s, p.2))) _
    exact hc.aestronglyMeasurable.indicator measurableSet_Iic |>.restrict
  have hbound (p : H) :
      ∀ᵐ s ∂volume, s ∈ Ι r₀ T → ‖cutIntegrand p s‖ ≤ M := by
    refine ae_of_all _ fun s hs => ?_
    rw [uIoc_of_le hr₀T] at hs
    by_cases h : s ≤ p.1
    · dsimp only [cutIntegrand]
      rw [indicator_of_mem (show s ∈ Iic p.1 from h)]
      change ‖derivPair (clamp (s, p.2))‖ ≤ M
      exact hM (clamp (s, p.2)) (hclamp_mem (s, p.2))
    · dsimp only [cutIntegrand]
      rw [indicator_of_notMem (show s ∉ Iic p.1 from h), norm_zero]
      exact hMnonneg
  have hcontAtIntegrand (p : H) :
      ∀ᵐ s ∂volume, s ∈ Ι r₀ T →
        ContinuousAt (fun p' => cutIntegrand p' s) p := by
    have hne : ∀ᵐ s ∂volume, s ≠ p.1 := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton p.1)] with s hs
      exact hs
    filter_upwards [hne] with s hs _
    by_cases h : s ≤ p.1
    · have hlt : s < p.1 := lt_of_le_of_ne h hs
      have hEq : (fun p' => cutIntegrand p' s) =ᶠ[𝓝 p]
          fun p' => dbar (s, p'.2) := by
        filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hlt]
          with p' hp'
        simp [cutIntegrand, hp'.le]
      have hcoord : ContinuousAt (fun p' : H => (s, p'.2)) p :=
        continuous_const.continuousAt.prodMk continuous_snd.continuousAt
      exact (hdbar.continuousAt.comp hcoord).congr_of_eventuallyEq hEq
    · have hlt : p.1 < s := lt_of_not_ge h
      have hEq : (fun p' => cutIntegrand p' s) =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hlt]
          with p' hp'
        simp [cutIntegrand, not_le_of_gt hp']
      exact continuousAt_const.congr_of_eventuallyEq hEq
  have hprimitive : Continuous primitive := by
    rw [continuous_iff_continuousAt]
    intro p
    exact intervalIntegral.continuousAt_of_dominated_interval
      (F := cutIntegrand) (bound := fun _ => M) (μ := volume) (a := r₀) (b := T)
      (Eventually.of_forall hmeas) (Eventually.of_forall hbound)
      intervalIntegrable_const (hcontAtIntegrand p)
  have hprimitive_eq {u b : ℝ} {x : RestartSpaceLift} (hu : u ∈ Icc r₀ T) :
      primitive (u, (b, x)) = ∫ s in r₀..u, dbar (s, (b, x)) := by
    dsimp [primitive, cutIntegrand]
    change (∫ s in r₀..T,
      ({s : ℝ | s ≤ u}.indicator (fun s => dbar (s, (b, x)))) s) = _
    rw [intervalIntegral.integral_indicator hu]
  have hprimitive_difference {r b : ℝ} {x : RestartSpaceLift}
      (hr : r ∈ Icc r₀ T) (hb : b ∈ Icc (0 : ℝ) T) (hx : x ∈ C) (hrb : r ≤ b) :
      (∫ s in r..b, derivPair (s, (b, x))) =
        primitive (b, (b, x)) - primitive (r, (b, x)) := by
    have hsection : Continuous (fun s : ℝ => dbar (s, (b, x))) :=
      hdbar.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
    have hInt (u : ℝ) : IntervalIntegrable (fun s : ℝ => dbar (s, (b, x))) volume r₀ u :=
      hsection.intervalIntegrable _ _
    have hSame : EqOn (fun s => derivPair (s, (b, x))) (fun s => dbar (s, (b, x))) [[r, b]] := by
      intro s hs
      have hs' : s ∈ Icc r b := by simpa [uIcc_of_le hrb] using hs
      have hsP : (s, (b, x)) ∈ S₀ :=
        ⟨⟨hr.1.trans hs'.1, hs'.2.trans hb.2⟩, ⟨hb, hx⟩⟩
      exact (hdbar_eq hsP).symm
    calc
      _ = ∫ s in r..b, dbar (s, (b, x)) := intervalIntegral.integral_congr hSame
      _ = (∫ s in r₀..b, dbar (s, (b, x))) - ∫ s in r₀..r, dbar (s, (b, x)) :=
        (intervalIntegral.integral_interval_sub_left (hInt b) (hInt r)).symm
      _ = primitive (b, (b, x)) - primitive (r, (b, x)) := by
        rw [← hprimitive_eq (u := b) ⟨hr.1.trans hrb, hb.2⟩,
          ← hprimitive_eq (u := r) hr]
  let Q (p : H) :=
    -lowerPair p - (primitive (p.2.1, p.2) - primitive p)
  have hQ : ContinuousOn Q S₀ := by
    have hbb : Continuous (fun p : H => primitive (p.2.1, p.2)) :=
      hprimitive.comp (continuous_snd.fst.prodMk continuous_snd)
    exact hLowerPair.neg.sub (hbb.sub hprimitive).continuousOn
  let rawLift (z : A × C) :=
    noisePathIntegral (W ω)
      (regularizedCovariantHeatKernel q ρ ε (z.1.1.2) (torusProj z.2))
      z.1.1.1 z.1.1.2
  let embed (z : A × C) : H := (z.1.1.1, (z.1.1.2, z.2.1))
  have hembed : Continuous embed := by fun_prop
  have hembed_mem (z : A × C) : embed z ∈ S₀ := by
    change (r₀ ≤ z.1.1.1 ∧ z.1.1.1 ≤ T) ∧
      ((0 ≤ z.1.1.2 ∧ z.1.1.2 ≤ T) ∧ z.2.1 ∈ C)
    rcases z.1.2 with ⟨hr₀r, hrb, hbT⟩
    exact ⟨⟨hr₀r, hrb.trans hbT⟩,
      ⟨⟨(le_of_lt hr₀).trans (hr₀r.trans hrb), hbT⟩, z.2.2⟩⟩
  have hQcomp : Continuous fun z : A × C => Q (embed z) :=
    hQ.comp_continuous hembed hembed_mem
  have hRawEq (z : A × C) : rawLift z = Q (embed z) := by
    have hr : z.1.1.1 ∈ Icc r₀ T :=
      ⟨z.1.2.1, z.1.2.2.1.trans z.1.2.2.2⟩
    have hb : z.1.1.2 ∈ Icc (0 : ℝ) T :=
      ⟨(le_of_lt hr₀).trans (z.1.2.1.trans z.1.2.2.1), z.1.2.2.2⟩
    have hraw := noisePathIntegral_restartZeroExtendedRegularizedKernel
      (W ω) q hρ hε z.1.2.2.1 (torusProj z.2)
    have hKernel : G (z.1.1.2, (z.1.1.2, z.2)) =
        (fun _ => (0 : OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)) := by
      funext y
      simp [G, restartZeroExtendedRegularizedKernel]
    have hEnd : pairKernel (W ω z.1.1.2) (G (z.1.1.2, (z.1.1.2, z.2))) = 0 := by
      rw [hKernel]
      exact pairKernel_zero _
    have hPrim := hprimitive_difference hr hb z.2.2 z.1.2.2.1
    calc
      rawLift z = noisePathIntegral (W ω)
          (restartZeroExtendedRegularizedKernel q ρ ε z.1.1.2 (torusProj z.2))
          z.1.1.1 z.1.1.2 := hraw.symm
      _ = pairKernel (W ω z.1.1.2) (G (z.1.1.2, (z.1.1.2, z.2))) -
          pairKernel (W ω z.1.1.1) (G (z.1.1.1, (z.1.1.2, z.2))) -
          ∫ s in z.1.1.1..z.1.1.2, derivPair (s, (z.1.1.2, z.2)) := by
        rfl
      _ = Q (embed z) := by
        rw [hEnd, zero_sub, hPrim]
  have hLift : Continuous rawLift := hQcomp.congr fun z => (hRawEq z).symm
  let proj (z : A × C) : A × Torus2 := (z.1, torusProj z.2)
  have hprojCont : Continuous proj :=
    continuous_fst.prodMk
      (torusProj_isOpenQuotientMap.continuous.comp
        (continuous_subtype_val.comp continuous_snd))
  have hprojSurj : Function.Surjective proj := by
    rintro ⟨p, x⟩
    obtain ⟨ξ, hξ, hξx⟩ := exists_restart_periodCube_rep x
    exact ⟨(p, ⟨ξ, hξ⟩), by simp [proj, hξx]⟩
  have hAcompact : IsCompact A := by
    let R := Icc r₀ T ×ˢ Icc (0 : ℝ) T
    have hR : IsCompact R := isCompact_Icc.prod isCompact_Icc
    have hClosed : IsClosed {p : ℝ × ℝ | p.1 ≤ p.2} :=
      isClosed_le continuous_fst continuous_snd
    have hEq : A = R ∩ {p : ℝ × ℝ | p.1 ≤ p.2} := by
      ext p
      change (r₀ ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T) ↔
        ((r₀ ≤ p.1 ∧ p.1 ≤ T) ∧ (0 ≤ p.2 ∧ p.2 ≤ T)) ∧ p.1 ≤ p.2
      constructor
      · rintro ⟨hr₀r, hrb, hbT⟩
        exact ⟨⟨⟨hr₀r, hrb.trans hbT⟩,
          ⟨(le_of_lt hr₀).trans (hr₀r.trans hrb), hbT⟩⟩, hrb⟩
      · rintro ⟨⟨⟨hr₀r, hrT⟩, ⟨hb₀, hbT⟩⟩, hrb⟩
        exact ⟨hr₀r, hrb, hbT⟩
    rw [hEq]
    exact hR.inter_right hClosed
  have hCcompact : IsCompact C := isCompact_Icc
  let _ : CompactSpace A :=
    isCompact_univ_iff.mp (isCompact_iff_isCompact_univ.mp hAcompact)
  let _ : CompactSpace C :=
    isCompact_univ_iff.mp (isCompact_iff_isCompact_univ.mp hCcompact)
  have hquot : Topology.IsQuotientMap proj :=
    Topology.IsQuotientMap.of_surjective_continuous hprojSurj hprojCont
  let target (z : A × Torus2) :=
    noisePathIntegral (W ω)
      (regularizedCovariantHeatKernel q ρ ε z.1.1.2 z.2) z.1.1.1 z.1.1.2
  have hcomp : Continuous fun z : A × C => target (proj z) := by
    simpa only [target, proj, rawLift] using hLift
  have htarget : Continuous target := hquot.continuous_iff.mpr hcomp
  simpa only [target] using htarget

end RestartSpatial

end YangMillsGlobal

end
