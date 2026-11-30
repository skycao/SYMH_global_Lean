/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalLagBandCutoffLimitIdentification
public import YangMillsGlobal.Stochastic.CylindricalLollipopCurvatureUniform
public import YangMillsGlobal.Stochastic.CylindricalLollipopDyadicVersion

import YangMillsGlobal.Stochastic.CylindricalLollipopPairingContinuity
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel

/-! # Uniform moment majorants for the curvature lollipop -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}

/-- The curvature lollipop of the uncut response has a measurable majorant on one common
probability-one event, with the normalized moment bound uniform in the lag horizon. -/
theorem eventually_exists_curvatureLollipop_uniformMajorant_with_pairMeas
    (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ {κ δ : ℝ}, 0 < κ → κ < 1 / 2 → 0 ≤ δ → δ ≤ κ / 12 →
      ∃ C : ℝ, 0 < C ∧ ∀ {T H C_B : ℝ},
        0 < T → T ≤ 1 → 0 < H → H ≤ 1 → 1 ≤ C_B →
        ∀ (ϰ : ℝ) {B : ℝ → Torus2 → OneFormVal 𝔤},
          IsYMFlowOn S (Icc 0 (T + H)) B →
          lossFactor S C₀ ϰ (T + H) B ≤ ENNReal.ofReal (C_B * (T + H) ^ (-δ)) →
        ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
          IsCovHeatKernelCurv S S.bracket (T + H) B q →
        ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass → χ ∈ dyadicCutoffClass →
        IsCylindricalWiener 𝓕 P W →
        let I := Icc (0 : ℝ) T
        let Q := I × Torus2
        ∃ (V : ℕ → Q × Ω → OneFormVal 𝔤) (u : Ω → ℝ → TestDual (OneFormVal 𝔤))
          (hVc : ∀ k ω, Continuous fun p => V k (p, ω)),
          (∀ k, Measurable (V k)) ∧
          (∀ k (p : Q), 0 < (p.1 : ℝ) → ∀ᵐ ω ∂P, Tendsto
            (fun r => noisePathIntegral (W ω)
              (fun s y => rhoEps ρ ((1 / 2 : ℝ) ^ k) ((p.1 : ℝ) - s) • q s y p.1 p.2) r p.1)
            (𝓝[>] (0 : ℝ)) (𝓝 (V k (p, ω)))) ∧
          (∀ᵐ ω ∂P,
            (∀ k (p : Q), (p.1 : ℝ) = 0 → V k (p, ω) = 0) ∧
            IsContNegHolderOn (-κ) I (u ω) ∧
            TendstoNegHolderUniformlyOn (-κ) I
              (fun k t => if ht : t ∈ I then torusContinuousTestDual
                ⟨fun x => V k ((⟨t, ht⟩, x), ω),
                  (hVc k ω).comp (continuous_const.prodMk continuous_id)⟩ else 0) (u ω) atTop) ∧
          (∀ b ∈ Ioc 0 T, ∀ s ∈ Ioc 0 H, ∀ x : Torus2,
            AEMeasurable (fun ω => pairKernel (u ω b) (fun y => q b y (b + s) x)) P) ∧
          ∃ D : Ω → ℝ≥0∞, Measurable D ∧
            (∀ᵐ ω ∂P, ENNReal.ofReal (H ^ (-(κ / 5))) *
              (⨆ b ∈ Ioc 0 T,
                covHolderNormCurv S S.bracket κ (-κ) H (fun t => B (b + t)) (u ω b)) ≤ D ω) ∧
            ∀ p : ℝ, 2 ≤ p → eLpNorm D (ENNReal.ofReal p) P ≤
              ENNReal.ofReal (C * C_B * Real.sqrt C_B * Real.sqrt p) := by
  classical
  filter_upwards [eventually_exists_curvatureLollipop_uniformMajorant_of_pairKernel S,
    eventually_exists_covariantLollipop_weighted_dyadic_moment (P := P) (W := W) S]
    with C₀ hNorm hBand
  intro κ δ hκ hκ₁ hδ hδκ
  obtain ⟨A, hA, hDom⟩ := hNorm hκ hκ₁ hδ hδκ
  obtain ⟨K, hK, hBand⟩ := hBand hκ hδ hδκ
  refine ⟨A * K, mul_pos hA hK, ?_⟩
  intro T H C_B hT hT₁ hH hH₁ hCB ϰ B hB hLoss q hq ρ χ hρ hχ hW I Q
  let U := T + H
  have hTU : T ≤ U := le_add_of_nonneg_right hH.le
  have hqT := IsCovHeatKernelCurv.mono_horizon S S.bracket hTU hq
  obtain ⟨A₀, _, hI⟩ := IsYMFlowOn.exists_isInitialClassFlow_of_Icc (κ := κ)
    hκ hT hT₁ (hB.mono (Icc_subset_Icc_right hTU))
  obtain ⟨X, u, hXc, hXm, hXPath, hULimit, hTested⟩ :=
    hI.exists_continuousCutoffLimit_with_uncutTestedResponse hκ
      (hκ₁.trans (by norm_num)) hT hT₁ hqT hρ hχ hW
  obtain ⟨F, Z, hF, hZm, hZc, hZEq, _, hYm, hYp⟩ :=
    hBand hT hT₁ hH hH₁ hCB ϰ hB hLoss hq hW
  let E (i : ℕ) := cylindricalDyadicBand H T i
  let Y (ω : Ω) := ⨆ i, ⨆ z : E i × Torus2,
    ENNReal.ofReal (z.1.1.1 ^ (κ / 2)) * ‖Z i (z, ω)‖ₑ
  have hUCont : ∀ᵐ ω ∂P, IsContNegHolderOn (-κ) (Icc 0 T) (u ω) :=
    hULimit.mono fun _ h => h.2.1
  have hPair (i : ℕ) (p : E i) (hb : 0 < p.1.2) (x : Torus2) :
      ∀ᵐ ω ∂P, pairKernel (u ω p.1.2) (fun y => q p.1.2 y (p.1.2 + p.1.1) x) =
        ∑ j, (hW.cylindricalIntegration (F i p x j) : Ω → ℝ) ω •
          stdOrthonormalBasis ℝ (OneFormVal 𝔤) j := by
    have hbT := p.2.2.2
    have hs := (cylindricalDyadicRadius_pos hH i).trans_le p.2.1.1
    have hsH := p.2.1.2.trans (two_mul_cylindricalDyadicRadius_le hH i)
    have hτ : p.1.2 + p.1.1 ≤ U := add_le_add hbT hsH
    let b : ℝ≥0 := ⟨p.1.2, hb.le⟩
    obtain ⟨Λ, Λ₀, L, Z₀, _, _, hΛ₀, _, _, _, hComponents, _⟩ :=
      hTested b (by exact_mod_cast hb) hbT
    let G (y : Torus2) := q p.1.2 y (p.1.2 + p.1.1) x
    have hG : ContDiff ℝ (⊤ : ℕ∞) (G ∘ torusProj) := by
      obtain ⟨ξ, rfl⟩ := torusProj_surjective x
      rw [← contDiffOn_univ]
      exact hq.1.comp (contDiff_const.prodMk (contDiff_id.prodMk
        (contDiff_const.prodMk contDiff_const))).contDiffOn
        (fun _ _ => ⟨hb, lt_add_of_pos_right _ hs, hτ⟩)
    have hRows (j : Fin (Module.finrank ℝ (OneFormVal 𝔤))) :
        (F i p x j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          spatialTestedRow q p.1.2 (fun z =>
            (G z).adjoint (stdOrthonormalBasis ℝ (OneFormVal 𝔤) j)) := by
      have hRow := hF i p x j
      rw [add_comm p.1.1 p.1.2] at hRow
      exact hRow.trans (spatialTestedRow_adjoint_terminalSlice_ae_eq_rowOn S
        (hB.mono Ioc_subset_Icc_self) hq (lt_add_of_pos_right _ hs) hτ x j).symm
    exact hW.ae_pairKernel_eq_sum_cylindricalIntegration_of_tested hG
      hΛ₀ hComponents (F i p x) hRows
  have hVMeas (b : ℝ) (hb : b ∈ Ioc 0 T) (s : ℝ) (hs : s ∈ Ioc 0 H) (x : Torus2) :
      AEMeasurable (fun ω => pairKernel (u ω b) (fun y => q b y (b + s) x)) P := by
    have hsB : (s, b) ∈ ⋃ i, cylindricalDyadicBand H T i := by
      rw [← Ioc_prod_Icc_eq_iUnion_cylindricalDyadicBand hH T]
      exact ⟨hs, Ioc_subset_Icc_self hb⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hsB
    let p : E i := ⟨(s, b), hi⟩
    refine (Finset.aemeasurable_fun_sum Finset.univ (fun j _ => by
      have hMeas := (Lp.stronglyMeasurable (hW.cylindricalIntegration (F i p x j))).measurable
      exact hMeas.aemeasurable.smul_const (stdOrthonormalBasis ℝ (OneFormVal 𝔤) j))).congr ?_
    filter_upwards [hPair i p hb.1 x] with ω hω
    exact hω.symm
  have hZPair (i : ℕ) (p : E i) (hb : 0 < p.1.2) (x : Torus2) :
      ∀ᵐ ω ∂P, ‖pairKernel (u ω p.1.2) (fun y => q p.1.2 y (p.1.2 + p.1.1) x)‖ =
        Z i ((p, x), ω) := by
    filter_upwards [hPair i p hb x, hZEq i p x] with ω hω hZ
    rw [hω, hZ]
    rfl
  let R := cylindricalDyadicRadius H
  let a := cylindricalDyadicRadius T
  let E' (i j : ℕ) := (Icc (a j) T × Icc (R i) (2 * R i)) × Torus2
  have ha (j : ℕ) : 0 < a j := cylindricalDyadicRadius_pos hT j
  have haT (j : ℕ) : a j ≤ T := by
    have hh := two_mul_cylindricalDyadicRadius_le hT j
    change 2 * a j ≤ T at hh
    linarith only [ha j, hh]
  let lift (i j : ℕ) (p : E' i j) : E i × Torus2 :=
    (⟨(p.1.2, p.1.1), p.1.2.property, (ha j).le.trans p.1.1.2.1, p.1.1.2.2⟩, p.2)
  have hLift (i j : ℕ) : Continuous (lift i j) := by
    refine (Continuous.subtype_mk ?_ _).prodMk continuous_snd
    exact (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
  have hAll : ∀ᵐ ω ∂P, ∀ i j (p : E' i j),
      ‖pairKernel (u ω p.1.1) (fun y => q p.1.1 y (p.1.1 + p.1.2.1) p.2)‖ =
        Z i (lift i j p, ω) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (E' i j)
    have : Countable D := hDc.to_subtype
    have hDense : ∀ᵐ ω ∂P, ∀ p : D,
        ‖pairKernel (u ω p.1.1.1) (fun y => q p.1.1.1 y (p.1.1.1 + p.1.1.2.1) p.1.2)‖ =
          Z i (lift i j p, ω) :=
      ae_all_iff.2 fun p =>
        hZPair i (lift i j p).1 ((ha j).trans_le p.1.1.1.2.1) p.1.2
    filter_upwards [hDense, hUCont] with ω hDense hu
    intro p
    exact congrFun (Continuous.ext_on hDd
      (continuousOn_pairKernel_lollipopOutgoing hκ (hκ₁.trans (by norm_num))
        (ha j) (haT j) (cylindricalDyadicRadius_pos hH i)
        (two_mul_cylindricalDyadicRadius_le hH i) hq hu).norm
      ((hZc i ω).comp (hLift i j)) (fun d hd => hDense ⟨d, hd⟩)) p
  have hValue : ∀ᵐ ω ∂P, ∀ b ∈ Ioc 0 T, ∀ s ∈ Ioc 0 H, ∀ x : Torus2,
      ENNReal.ofReal (s ^ (κ / 2) * ‖pairKernel (u ω b) (fun y => q b y (b + s) x)‖)
        ≤ Y ω := by
    filter_upwards [hAll] with ω hω b hb s hs x
    have hsB : (s, b) ∈ ⋃ i, cylindricalDyadicBand H T i := by
      rw [← Ioc_prod_Icc_eq_iUnion_cylindricalDyadicBand hH T]
      exact ⟨hs, Ioc_subset_Icc_self hb⟩
    have hbB : (b, b) ∈ ⋃ i, cylindricalDyadicBand T T i := by
      rw [← Ioc_prod_Icc_eq_iUnion_cylindricalDyadicBand hT T]
      exact ⟨hb, Ioc_subset_Icc_self hb⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hsB
    obtain ⟨j, hj⟩ := mem_iUnion.mp hbB
    let p : E' i j := ((⟨b, hj.1.1, hb.2⟩, ⟨s, hi.1⟩), x)
    have heq := hω i j p
    change ‖pairKernel (u ω b) (fun y => q b y (b + s) x)‖ =
      Z i ((⟨(s, b), hi⟩, x), ω) at heq
    have hZ₀ : 0 ≤ Z i ((⟨(s, b), hi⟩, x), ω) := heq ▸ norm_nonneg _
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _), heq,
      ← Real.norm_of_nonneg hZ₀, ofReal_norm]
    exact le_iSup_of_le i (le_iSup_of_le ((⟨(s, b), hi⟩, x) : E i × Torus2) le_rfl)
  obtain ⟨D, hD, hDdom, hDp⟩ := hDom hT hH hH₁ hCB ϰ hB hLoss hq
    (K := K * C_B) (mul_nonneg hK.le (zero_le_one.trans hCB)) hYm
    (fun p hp => (hYp p hp).trans_eq (congrArg ENNReal.ofReal (by ring))) hUCont hValue
  refine ⟨X, u, hXc, hXm, hXPath, hULimit, hVMeas, D, hD, hDdom, fun p hp => ?_⟩
  exact (hDp p hp).trans_eq (congrArg ENNReal.ofReal (by ring))

/-- The curvature lollipop has a measurable majorant of its normalized norm. -/
theorem eventually_exists_curvatureLollipop_uniformMajorant
    (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ {κ δ : ℝ}, 0 < κ → κ < 1 / 2 → 0 ≤ δ → δ ≤ κ / 12 →
      ∃ C : ℝ, 0 < C ∧ ∀ {T H C_B : ℝ},
        0 < T → T ≤ 1 → 0 < H → H ≤ 1 → 1 ≤ C_B →
        ∀ (ϰ : ℝ) {B : ℝ → Torus2 → OneFormVal 𝔤},
          IsYMFlowOn S (Icc 0 (T + H)) B →
          lossFactor S C₀ ϰ (T + H) B ≤ ENNReal.ofReal (C_B * (T + H) ^ (-δ)) →
        ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
          IsCovHeatKernelCurv S S.bracket (T + H) B q →
        ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass → χ ∈ dyadicCutoffClass →
        IsCylindricalWiener 𝓕 P W →
        let I := Icc (0 : ℝ) T
        let Q := I × Torus2
        ∃ (V : ℕ → Q × Ω → OneFormVal 𝔤) (u : Ω → ℝ → TestDual (OneFormVal 𝔤))
          (hVc : ∀ k ω, Continuous fun p => V k (p, ω)),
          (∀ k, Measurable (V k)) ∧
          (∀ k (p : Q), 0 < (p.1 : ℝ) → ∀ᵐ ω ∂P, Tendsto
            (fun r => noisePathIntegral (W ω)
              (fun s y => rhoEps ρ ((1 / 2 : ℝ) ^ k) ((p.1 : ℝ) - s) • q s y p.1 p.2) r p.1)
            (𝓝[>] (0 : ℝ)) (𝓝 (V k (p, ω)))) ∧
          (∀ᵐ ω ∂P,
            (∀ k (p : Q), (p.1 : ℝ) = 0 → V k (p, ω) = 0) ∧
            IsContNegHolderOn (-κ) I (u ω) ∧
            TendstoNegHolderUniformlyOn (-κ) I
              (fun k t => if ht : t ∈ I then torusContinuousTestDual
                ⟨fun x => V k ((⟨t, ht⟩, x), ω),
                  (hVc k ω).comp (continuous_const.prodMk continuous_id)⟩ else 0) (u ω) atTop) ∧
          ∃ D : Ω → ℝ≥0∞, Measurable D ∧
            (∀ᵐ ω ∂P, ENNReal.ofReal (H ^ (-(κ / 5))) *
              (⨆ b ∈ Ioc 0 T,
                covHolderNormCurv S S.bracket κ (-κ) H (fun t => B (b + t)) (u ω b)) ≤ D ω) ∧
            ∀ p : ℝ, 2 ≤ p → eLpNorm D (ENNReal.ofReal p) P ≤
              ENNReal.ofReal (C * C_B * Real.sqrt C_B * Real.sqrt p) := by
  filter_upwards [eventually_exists_curvatureLollipop_uniformMajorant_with_pairMeas
    (P := P) (W := W) S] with C₀ hSource
  intro κ δ hκ hκ₁ hδ hδκ
  obtain ⟨C, hC, hSource⟩ := hSource hκ hκ₁ hδ hδκ
  refine ⟨C, hC, ?_⟩
  intro T H C_B hT hT₁ hH hH₁ hCB ϰ B hB hLoss q hq ρ χ hρ hχ hW I Q
  obtain ⟨X, u, hXc, hXm, hXPath, hULimit, _, hMoment⟩ :=
    hSource hT hT₁ hH hH₁ hCB ϰ hB hLoss hq hρ hχ hW
  exact ⟨X, u, hXc, hXm, hXPath, hULimit, hMoment⟩

end YangMillsGlobal
end
