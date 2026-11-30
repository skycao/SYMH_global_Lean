/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.KernelUniqueness
public import YangMillsGlobal.Heat.RayTransport
public import YangMillsGlobal.Stochastic.CylindricalHiggsLollipopRows
public import YangMillsGlobal.Stochastic.CylindricalHiggsLollipopSpatialGradient

import YangMillsGlobal.Heat.MixedFirstKernelGradients
import YangMillsGlobal.Heat.RayTransportSpatialIncrement
import YangMillsGlobal.Heat.TransportInverse
import YangMillsGlobal.Stochastic.CylindricalLollipopSpatialIncrements
import YangMillsGlobal.Stochastic.CylindricalLollipopTerminalVariation

/-! # Spatial increments of the outgoing Higgs lollipop -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Integrate the covariant gradient along a fixed-time ray to bound the
squared Higgs kernel increment in the source position. -/
theorem exists_integral_norm_sq_higgsLollipop_spatialIncrement_le (S : YMHSetting n 𝔤 V) :
    ∃ C : ℝ, 0 < C ∧ ∀ {C₀ U : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      0 ≤ C₀ → ∀ (hB : IsYMFlowOn S (Ioc 0 U) B),
      ∀ {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) U B K →
      let M := gronwallPertLoss S C₀ U B 2
      M ≠ ⊤ → ∀ {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ U), t - s ≤ 2 →
        ∀ x δ : Fin 2 → ℝ,
        let hSlice : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
            (Icc t t ×ˢ univ) := hB.1.continuousOn.mono (prod_mono
              (fun _ hz => ⟨(hs.trans hst).trans_le hz.1, hz.2.trans ht⟩) Subset.rfl)
        let L := transportAlongRay ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
          S.inner_rhoStar_left hSlice x 0 δ 1
        (∫ y, ‖K s y t (torusProj (x + δ)) - L.comp (K s y t (torusProj x))‖ ^ 2) ≤
          C * M.toReal * (t - s)⁻¹ ^ 2 * (δ 0 ^ 2 + δ 1 ^ 2) := by
  obtain ⟨C, hC, hGrad⟩ := exists_integral_norm_sq_higgsLollipop_terminalGradient_le S
  refine ⟨2 * C, by positivity, ?_⟩
  intro C₀ U B hC₀ hB K hK M hM s t hs hst ht hLag x δ hSlice L
  let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  let Z (r : ℝ) := torusProj (x + r • δ)
  let H (j : Fin 2) (p : ℝ × Torus2) := higgsTerminalGradientKernel S B K j s p.2 t (Z p.1)
  let N (y : Torus2) := K s y t (torusProj (x + δ)) - L.comp (K s y t (torusProj x))
  have hH (j : Fin 2) : Continuous (H j) := by
    apply (IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
    exact (contDiffOn_higgsTerminalGradientKernel S ((hs.trans hst).trans_le ht) hB hK j)
      |>.continuousOn.comp_continuous
        (continuous_const.prodMk (continuous_snd.prodMk
          (continuous_const.prodMk (continuous_const.add (continuous_fst.smul continuous_const)))))
        (fun _ => ⟨hs, hst, ht⟩)
  have hKernel (z : Torus2) : Continuous (fun y => K s y t z) :=
    continuous_terminalKernel_sourceSlice hK.1 hs hst ht z
  have hN : Continuous N := (hKernel _).sub (continuous_const.clm_comp (hKernel _))
  have hRay (y : Torus2) (v : V) :
      ‖N y v‖ ≤ ∫ r in (0 : ℝ)..1, ‖(∑ j, δ j • H j (r, y)) v‖ := by
    let F (r : ℝ) := K s y t (Z r) v
    let D (r : ℝ) := ∑ j, δ j • torusPartial j (K s y t) (Z r) v
    let G (r : ℝ) := (∑ j, δ j • H j (r, y)) v
    have hG : Continuous G :=
      (continuous_finsetSum _ fun j _ => ((hH j).comp
        (continuous_id.prodMk (continuous_const (y := y)))).const_smul (δ j)).clm_apply
          (continuous_const (y := v))
    have hID (r : ℝ) : D r + act (connectionAlongRay B t x 0 δ r) (F r) = G r := by
      simp only [D, F, G, H, Z, higgsTerminalGradientKernel, covDTerminalKernel, add_apply,
        ContinuousLinearMap.comp_apply, kernelConnection, LinearMap.coe_toContinuousLinearMap',
        sum_apply, smul_apply, smul_add, Finset.sum_add_distrib, connectionAlongRay,
        mul_zero, add_zero, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, act]
    have h := norm_sub_transportAlongRay_zero_apply_le_integral act S.inner_rhoStar_left hSlice
      le_rfl x δ hG.norm (f := F) (f' := D) (fun r _ =>
        (hasDerivAt_terminalKernel_column_ray hK.1 hs hst ht y x δ v r).hasDerivWithinAt)
      (fun r _ => by rw [hID r])
    simpa only [N, F, Z, G, sub_apply, ContinuousLinearMap.comp_apply, zero_smul, one_smul,
      add_zero] using h
  exact (integral_norm_sq_le_of_directional_ray_bound δ hH hN
    (fun r j => hGrad hC₀ hB hK hM hs hst ht hLag j (Z r)) hRay).trans_eq (by ring)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {w : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}

/-- The actual outgoing Higgs pairing and its scalar norm have spatial
Gaussian increments on the original Wiener window. -/
theorem exists_eLpNorm_sub_higgsLollipop_spatialIncrement_le (S : YMHSetting n 𝔤 V) :
    ∃ C : ℝ, 0 < C ∧ ∀ {C₀ U : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      0 ≤ C₀ → ∀ (hB : IsYMFlowOn S (Ioc 0 U) B),
      ∀ {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) U B K →
      let M := gronwallPertLoss S C₀ U B 2
      M ≠ ⊤ → ∀ {t a : ℝ} (ht : 0 < t) (hta : t < a) (ha : a ≤ U), a ≤ 2 →
        ∀ (x δ : Fin 2 → ℝ) (hW : IsCylindricalWiener 𝓕 P w) {Ψ : Ω → TestDual V},
        (∀ (φ : testFunctions) (v : V), ∃ J : cylindricalIntervalClosure V,
          (J : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            covariantSpatialTestedRow K t ⇑(testComponentEmbedding v φ) ∧
          (fun ω => inner ℝ v (Ψ ω φ)) =ᵐ[P]
            (hW.noiseHiggs.cylindricalIntegration J : Ω → ℝ)) →
        ∀ p : ℝ, 2 ≤ p →
          let hSlice : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
              (Icc a a ×ˢ univ) := hB.1.continuousOn.mono (prod_mono
                (fun _ hz => ⟨(ht.trans hta).trans_le hz.1, hz.2.trans ha⟩) Subset.rfl)
          let L := transportAlongRay ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
            S.inner_rhoStar_left hSlice x 0 δ 1
          let X (ω : Ω) := pairKernel (Ψ ω) (fun y => K t y a (torusProj (x + δ)))
          let Y (ω : Ω) := pairKernel (Ψ ω) (fun y => K t y a (torusProj x))
          let D := ENNReal.ofReal (Real.sqrt ((p + 2) * ((Module.finrank ℝ V : ℝ) *
            ((C * M.toReal * (δ 0 ^ 2 + δ 1 ^ 2)) * (a - t)⁻¹))))
          eLpNorm (fun ω => X ω - L (Y ω)) (ENNReal.ofReal p) P ≤ D ∧
            eLpNorm (fun ω => ‖X ω‖ - ‖Y ω‖) (ENNReal.ofReal p) P ≤ D := by
  obtain ⟨C, hC, hSpatial⟩ := exists_integral_norm_sq_higgsLollipop_spatialIncrement_le S
  refine ⟨C, hC, ?_⟩
  intro C₀ U B hC₀ hB K hK M hM t a ht hta ha ha₂ x δ hW Ψ hΨ p hp hSlice L X Y D
  obtain ⟨F, hF, hPairF⟩ := exists_higgsLollipop_outgoing_sameWiener
    S hB hK ht hta ha (torusProj (x + δ)) hW hΨ
  obtain ⟨G, hG, hPairG⟩ := exists_higgsLollipop_outgoing_sameWiener
    S hB hK ht hta ha (torusProj x) hW hΨ
  let A := C * M.toReal * (δ 0 ^ 2 + δ 1 ^ 2)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let Q (u : ℝ) (y : Torus2) := K u y a (torusProj (x + δ)) - L.comp (K u y a (torusProj x))
  have hKi (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) t) : Integrable (fun y => ‖Q u y‖ ^ 2) := by
    have hKernel (z : Torus2) : Continuous (fun y => K u y a z) :=
      continuous_terminalKernel_sourceSlice hK.1 hu.1 (hu.2.trans_lt hta) ha z
    have hCont : Continuous (Q u) := (hKernel _).sub (continuous_const.clm_comp (hKernel _))
    exact (hCont.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hBound (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) t) : (∫ y, ‖Q u y‖ ^ 2) ≤ A * (a - u)⁻¹ ^ 2 := by
    have hLag : a - u ≤ 2 := (sub_le_self a hu.1.le).trans ha₂
    exact (hSpatial hC₀ hB hK hM hu.1 (hu.2.trans_lt hta) ha hLag x δ).trans_eq
      (by dsimp only [A]; ring)
  have hPair : eLpNorm (fun ω => X ω - L (Y ω)) (ENNReal.ofReal p) P ≤ D := by
    have hAE : (fun ω => X ω - L (Y ω)) =ᵐ[P]
        fun ω => hW.noiseHiggs.cylindricalVectorIntegral F ω -
          L (hW.noiseHiggs.cylindricalVectorIntegral G ω) := by
      filter_upwards [hPairF, hPairG] with ω hFω hGω
      change X ω = _ at hFω
      change Y ω = _ at hGω
      rw [hFω, hGω]
    rw [eLpNorm_congr_ae hAE]
    exact hW.noiseHiggs.eLpNorm_sub_transportedVectorIntegral_le_of_slices
      L ht.le hta hA hp hF hG hKi hBound
  refine ⟨hPair, ?_⟩
  have hIso (v : V) : ‖L v‖ = ‖v‖ :=
    norm_transportAlongRay_apply ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
      S.inner_rhoStar_left hSlice x δ (show (0 : ℝ) ∈ Icc 0 (a - a) by simp)
      (show (1 : ℝ) ∈ Icc 0 1 by simp) v
  have hX : AEStronglyMeasurable X P :=
    (hW.noiseHiggs.stronglyMeasurable_cylindricalVectorIntegral F).aestronglyMeasurable.congr
      hPairF.symm
  have hY : AEStronglyMeasurable Y P :=
    (hW.noiseHiggs.stronglyMeasurable_cylindricalVectorIntegral G).aestronglyMeasurable.congr
      hPairG.symm
  refine (eLpNorm_mono (g := fun ω => X ω - L (Y ω))
    (hX.norm.sub hY.norm) (fun ω => ?_)).trans hPair
  change ‖‖X ω‖ - ‖Y ω‖‖ ≤ ‖X ω - L (Y ω)‖
  rw [Real.norm_eq_abs, ← hIso (Y ω)]
  exact abs_norm_sub_norm_le _ _

end YangMillsGlobal

end
