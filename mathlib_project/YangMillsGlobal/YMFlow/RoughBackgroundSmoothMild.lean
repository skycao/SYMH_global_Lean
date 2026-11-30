/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.RoughBackgroundNormalizedForce

import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.YMFlow.Gauge.ChartRestart
import YangMillsGlobal.YMFlow.Gauge.ChartSmoothBootstrap
import YangMillsGlobal.YMFlow.RoughBackgroundClassical
import YangMillsGlobal.YMFlow.SlabCalculus

/-! # Joint regularity of the rough DeTurck trajectory at positive times -/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private noncomputable local instance backgroundSmoothDirectionGroup :
    NormedAddCommGroup ((Fin 2 → ℝ) →L[ℝ] OneFormVal 𝔤) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

private noncomputable local instance backgroundSmoothDirectionSpace :
    NormedSpace ℝ ((Fin 2 → ℝ) →L[ℝ] OneFormVal 𝔤) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

private noncomputable local instance backgroundSmoothEndGroup :
    NormedAddCommGroup (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

private noncomputable local instance backgroundSmoothEndSpace :
    NormedSpace ℝ (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

/-- The smooth Yang–Mills velocity also gives the time derivative within the
closed slab at its endpoints. -/
theorem hasDerivWithinAt_YMFlow_Icc (S : YMHSetting n 𝔤 V)
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc a b) B) {t : ℝ} (ht : t ∈ Icc a b) (x : Torus2) :
    HasDerivWithinAt (fun s => B s x) (-covDivCurvature S (B t) x) (Icc a b) t := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hTime : Continuous (fun s : ℝ => (s, y)) := continuous_id.prodMk continuous_const
  have hMap : MapsTo (fun s : ℝ => (s, y)) (Icc a b) (Icc a b ×ˢ univ) :=
    fun _ hs => ⟨hs, mem_univ _⟩
  have hD (i j : Fin 2) : ContinuousOn (fun s =>
      covD S.bracket (B s) j (fun z => curvature S (B s) z j i) (torusProj y)) (Icc a b) := by
    have hF := Proofs.contDiffOn_curvature_torusLift S hab (m := (⊤ : ℕ∞))
      (by simpa using hB.1) j i
    have hCov := Proofs.contDiffOn_covD_torusLift S.bracket hab (m := (⊤ : ℕ∞))
      (u := fun s z => curvature S (B s) z j i) hB.1 (by simpa using hF) j
    exact hCov.continuousOn.comp hTime.continuousOn hMap
  have hVel : ContinuousOn (fun s => -covDivCurvature S (B s) (torusProj y)) (Icc a b) := by
    apply ContinuousOn.neg
    unfold covDivCurvature
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => 𝔤)).comp_continuousOn
    apply continuousOn_pi.mpr
    intro i
    exact (continuousOn_finsetSum _ (fun j _ => hD i j)).neg
  refine hasDerivWithinAt_Icc_of_interior hab
    (hB.1.continuousOn.comp hTime.continuousOn hMap) hVel (fun s hs => ?_) ht
  exact hB.2 s (by rwa [interior_Icc]) (torusProj y)

/-- The background velocity is valid within its full closed time slab. -/
theorem hasDerivWithinAt_backgroundYM (S : YMHSetting n 𝔤 V)
    {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Torus2) :
    HasDerivWithinAt (fun s => B s x) (-covDivCurvature S (B t) x) (Icc 0 T) t :=
  hasDerivWithinAt_YMFlow_Icc S hT hB ht x

/-- A Yang–Mills solution on the positive slab has its classical time
velocity within the slab, including at the terminal slice. -/
theorem hasDerivWithinAt_YMFlow_Ioc (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Ioc 0 T) B) {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
    HasDerivWithinAt (fun s => B s x) (-covDivCurvature S (B t) x) (Ioc 0 T) t := by
  have hat : t / 2 < t := half_lt_self ht.1
  have sub : Icc (t / 2) T ⊆ Ioc 0 T :=
    fun _ hs => ⟨(half_pos ht.1).trans_le hs.1, hs.2⟩
  have hs : IsYMFlowOn S (Icc (t / 2) T) B :=
    ⟨hB.1.mono (prod_mono_left sub), fun s hs => hB.2 s (interior_mono sub hs)⟩
  apply (hasDerivWithinAt_YMFlow_Icc S (hat.trans_le ht.2) hs ⟨hat.le, ht.2⟩ x)
    |>.mono_of_mem_nhdsWithin
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hat), self_mem_nhdsWithin]
    with s ha hs
  exact ⟨ha.le, hs.2⟩

/-- The actual flat mild path is jointly smooth on the positive slab and has
classical velocity given by its Laplacian and flat forcing. -/
theorem smooth_and_hasDerivWithinAt_backgroundRoughMild_positiveSlab (S : YMHSetting n 𝔤 V)
    {κ b γ T : ℝ} (hκ : 0 < κ) (hT : 0 < T) (hT₁ : T ≤ 1) (hb : b < 1)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc 0 T ×ˢ univ))
    {u₀ : TestDual (OneFormVal 𝔤)} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    (f : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal 𝔤)))
    (U : C(Icc (0 : ℝ) T, TorusJetFields (OneFormVal 𝔤)))
    (J : Icc (0 : ℝ) T → torusC1Submodule (OneFormVal 𝔤))
    (hU : ∀ t : Icc (0 : ℝ) T, U t = roughJetWeight γ t (J t))
    (hJ : ∀ t : Ioc (0 : ℝ) T, ∀ x : Torus2,
      (J ⟨t, t.2.1.le, t.2.2⟩).1.1 x =
        heatFlow t u₀ x + (roughFlatJetDuhamel hT.le b f t).1.1 x)
    (hForce : ∀ t : Ioc (0 : ℝ) T, ∀ x : Torus2,
      roughHeatUnweight hT.le b f t x =
        backgroundFlatForcing S (B t) (J ⟨t, t.2.1.le, t.2.2⟩).1.1 x) :
    let u (s : ℝ) := (J (projIcc 0 T hT.le s)).1.1
    ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
      (Ioc 0 T ×ˢ univ) ∧
    ∀ t ∈ Ioc 0 T, ∀ x,
      HasDerivWithinAt (fun s => u s x)
        (flatLap (u t) x + backgroundFlatForcing S (B t) (u t) x) (Ioc 0 T) t := by
  intro u
  obtain ⟨bg, Ψ, hΨ, hBg, hFactor⟩ := exists_smooth_backgroundFlatForcing_factorization S hT hB
  let P : C(Ioc (0 : ℝ) T, torusC1Submodule (OneFormVal 𝔤)) :=
    ⟨fun t => J ⟨t, t.2.1.le, t.2.2⟩, continuous_roughMildFirstJet U J hU⟩
  have hMild : IsPositiveJetMild Ψ univ (fun t => bg t) P := by
    refine ⟨fun _ _ => mem_univ _, ?_⟩
    intro a ℓ ha hℓ _ haℓ
    obtain ⟨g, hg, _⟩ := exists_roughFlatJetDuhamel_restart_shift hT.le hT₁ hb f ha hℓ haℓ
    refine ⟨g, ?_, ?_⟩
    · intro s x
      rw [hg]
      let t := positiveSlabShift ha haℓ s
      exact (hForce t x).trans (hFactor t (P t) x).symm
    · intro s
      let r : Ioc (0 : ℝ) T := ⟨a, ha, (le_add_of_nonneg_right hℓ).trans haℓ⟩
      let t := positiveSlabShift ha haℓ s
      have hrt : (r : ℝ) ≤ t := le_add_of_nonneg_right s.2.1
      have hR := roughMildFirstJet_restart hκ hT.le hT₁ hb hu₀ f J hJ r t hrt
      have h₀ : positiveSlabShift ha haℓ ⟨0, le_rfl, hℓ⟩ = r := Subtype.ext (add_zero a)
      have hlag : (t : ℝ) - r = (s : ℝ) := add_sub_cancel_left a (s : ℝ)
      have hShift := intervalIntegral.integral_comp_add_left (a := 0) (b := (s : ℝ))
        (f := fun v => flatHeatSmoothing (OneFormVal 𝔤) (a + (s : ℝ) - v)
          (roughHeatUnweight hT.le b f v)) a
      simp only [add_zero] at hShift
      have hDuh : (∫ v in (r : ℝ)..(t : ℝ), flatHeatSmoothing (OneFormVal 𝔤) ((t : ℝ) - v)
          (roughHeatUnweight hT.le b f v)) = roughFlatJetDuhamel hℓ 0 g s := by
        change (∫ v in a..a + (s : ℝ), flatHeatSmoothing (OneFormVal 𝔤) (a + (s : ℝ) - v)
          (roughHeatUnweight hT.le b f v)) = _
        rw [← hShift, roughFlatJetDuhamel]
        apply intervalIntegral.integral_congr_Ioo_of_le s.2.1
        intro v hv
        have hv' : v ∈ Icc (0 : ℝ) ℓ := ⟨hv.1.le, hv.2.le.trans s.2.2⟩
        change flatHeatSmoothing (OneFormVal 𝔤) (a + (s : ℝ) - (a + v))
          (roughHeatUnweight hT.le b f (a + v)) =
            flatHeatSmoothing (OneFormVal 𝔤) ((s : ℝ) - v)
              (v ^ (-(0 : ℝ)) • IccExtend hℓ g v)
        rw [add_sub_add_left_eq_sub, neg_zero, Real.rpow_zero, one_smul,
          IccExtend_of_mem hℓ g hv', hg ⟨v, hv'⟩]
      rw [h₀]
      rw [hlag, hDuh] at hR
      exact hR
  have hValue (s : Ioc (0 : ℝ) T) : (P s).1.1 = u s := by
    dsimp [P, u]
    rw [projIcc_of_mem hT.le ⟨s.2.1.le, s.2.2⟩]
  have hSmooth : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
      (Ioc 0 T ×ˢ univ) :=
    hMild.contDiffOn_infty_positiveSlab hT₁ isOpen_univ hΨ.contDiffOn
      (hBg.mono (prod_mono_left Ioc_subset_Icc_self)) (v := fun t => u t)
      (fun t => congrArg (fun v : C(Torus2, OneFormVal 𝔤) => (v : Torus2 → OneFormVal 𝔤))
        (hValue t))
  refine ⟨hSmooth, fun t ht x => ?_⟩
  have hPart (j : Fin 2) :=
    exists_torusFirstJetPath_of_contDiffOn_Ioc
      (f := fun s => torusPartial j (u s))
      (contDiffOn_torusPartial_Ioc (f := fun s => u s) (m := 1) (hSmooth.of_le (by simp)) j)
  choose W hW using hPart
  have hW' (j : Fin 2) (s : Ioc (0 : ℝ) T) :
      (W j s).1.1 = torusFirstJetPartialCLM j (P s) := by
    ext y
    rw [hW, torusFirstJetPartialCLM_apply, hValue]
  have hat : t / 2 < t := half_lt_self ht.1
  have haT : t / 2 ≤ T := hat.le.trans ht.2
  have hLen : T - t / 2 ≤ 1 := (sub_le_self _ (half_pos ht.1).le).trans hT₁
  let w : Icc (t / 2) T := ⟨t, hat.le, ht.2⟩
  obtain ⟨F, hF, hDeriv⟩ := hMild.exists_window_derivative W hW' (half_pos ht.1) haT le_rfl hLen
  have hPDeriv := (ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivWithinAt t (hDeriv w)
  have hLap := flatLaplacianMap_eq_sum_of_firstJets (P ⟨t, ht⟩)
    (fun j => W j ⟨t, ht⟩) (fun j => hW' j ⟨t, ht⟩)
    (contDiff_two_of_torusFirstJet_partials _ _ (fun j => hW' j ⟨t, ht⟩))
  have hLapX : (∑ j, torusFirstJetPartialCLM j (W j ⟨t, ht⟩)) x = flatLap (u t) x := by
    rw [← hLap]
    change flatLap (P ⟨t, ht⟩).1.1 x = flatLap (u t) x
    rw [hValue]
  have hFx : F w x = backgroundFlatForcing S (B t) (u t) x := by
    exact (hF w x).trans ((hFactor t (P ⟨t, ht⟩) x).trans (by rw [hValue]))
  refine HasDerivWithinAt.mono_of_mem_nhdsWithin (t := Icc (t / 2) T) ?_ ?_
  · simp only [ContinuousMap.evalCLM_apply, ContinuousMap.add_apply] at hPDeriv
    change HasDerivWithinAt _
      ((∑ j, torusFirstJetPartialCLM j (W j ⟨t, ht⟩)) x + F w x) (Icc (t / 2) T) t at hPDeriv
    rw [hLapX, hFx] at hPDeriv
    apply hPDeriv.congr_of_mem ?_ w.2
    intro s hs
    let p := projIcc (t / 2) T haT s
    change u s x = (P ⟨↑p, (half_pos ht.1).trans_le p.2.1, p.2.2⟩).1.1 x
    rw [hValue, show (p : ℝ) = s from
      congrArg Subtype.val (projIcc_of_mem haT hs)]
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hat), self_mem_nhdsWithin]
      with s hs hs'
    exact ⟨hs.le, hs'.2⟩

/-- A flat mild trajectory with the actual smooth-background force is jointly smooth
on the positive slab, including the terminal slice. -/
theorem contDiffOn_infty_backgroundRoughMild_positiveSlab (S : YMHSetting n 𝔤 V)
    {κ b γ T : ℝ} (hκ : 0 < κ) (hT : 0 < T) (hT₁ : T ≤ 1) (hb : b < 1)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc 0 T ×ˢ univ))
    {u₀ : TestDual (OneFormVal 𝔤)} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    (f : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal 𝔤)))
    (U : C(Icc (0 : ℝ) T, TorusJetFields (OneFormVal 𝔤)))
    (J : Icc (0 : ℝ) T → torusC1Submodule (OneFormVal 𝔤))
    (hU : ∀ t : Icc (0 : ℝ) T, U t = roughJetWeight γ t (J t))
    (hJ : ∀ t : Ioc (0 : ℝ) T, ∀ x : Torus2,
      (J ⟨t, t.2.1.le, t.2.2⟩).1.1 x =
        heatFlow t u₀ x + (roughFlatJetDuhamel hT.le b f t).1.1 x)
    (hForce : ∀ t : Ioc (0 : ℝ) T, ∀ x : Torus2,
      roughHeatUnweight hT.le b f t x =
        backgroundFlatForcing S (B t) (J ⟨t, t.2.1.le, t.2.2⟩).1.1 x) :
    ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) =>
      (J (projIcc 0 T hT.le q.1)).1.1 (torusProj q.2)) (Ioc 0 T ×ˢ univ) :=
  (smooth_and_hasDerivWithinAt_backgroundRoughMild_positiveSlab S
    hκ hT hT₁ hb hB hu₀ f U J hU hJ hForce).1

end YangMillsGlobal
