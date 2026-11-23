module

public import YangMillsGlobal.YMFlow.RoughBackgroundNormalizedForce

import YangMillsGlobal.YMFlow.Gauge.ChartRestart
import YangMillsGlobal.YMFlow.Gauge.ChartSmoothBootstrap

/-! # Joint regularity of the rough DeTurck trajectory at positive times -/

public section

open MeasureTheory Set
open scoped ContDiff Interval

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
      (J (projIcc 0 T hT.le q.1)).1.1 (torusProj q.2)) (Ioc 0 T ×ˢ univ) := by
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
  exact hMild.contDiffOn_infty_positiveSlab hT₁ isOpen_univ hΨ.contDiffOn
    (hBg.mono (prod_mono_left Ioc_subset_Icc_self))
    (v := fun t => (J (projIcc 0 T hT.le t)).1.1) (fun t =>
      congrArg (fun q => ((J q).1.1 : Torus2 → OneFormVal 𝔤))
        (projIcc_of_mem hT.le ⟨t.2.1.le, t.2.2⟩).symm)

end YangMillsGlobal
