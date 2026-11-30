/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalKernelDyadicSmoothing
public import YangMillsGlobal.Stochastic.CylindricalLollipopWeightedMoments

import YangMillsGlobal.Stochastic.CylindricalKernelChaining
import YangMillsGlobal.Stochastic.CylindricalKernelMovingTerminalTorus

/-! # Dyadic aggregation of the scalar covariant lollipop -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace YangMillsGlobal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

private theorem eLpNorm_iSup_le_of_cylindricalDyadicRadius_bound
    {Y : ℕ → Ω → ℝ≥0∞} (hY : ∀ i, Measurable (Y i)) {p H α : ℝ} (hp : 1 ≤ p)
    (hα : 0 < α) {B : ℝ≥0∞}
    (hB : ∀ i, eLpNorm (Y i) (ENNReal.ofReal p) P ≤
      B * ENNReal.ofReal (cylindricalDyadicRadius H i) ^ α) :
    eLpNorm (fun ω => ⨆ i, Y i ω) (ENNReal.ofReal p) P ≤
      B * ENNReal.ofReal H ^ α * ((2 : ℝ≥0∞) ^ (-α) * (1 - (2 : ℝ≥0∞) ^ (-α))⁻¹) := by
  have hsum : eLpNorm (fun ω => ∑' i, Y i ω) (ENNReal.ofReal p) P ≤
      ∑' i, B * ENNReal.ofReal (cylindricalDyadicRadius H i) ^ α := by
    have h := eLpNorm_tsum_weighted_iSup_ennreal_le (P := P) (ι := fun _ => Unit)
      (D := fun i _ => Y i) (fun i _ => hY i) hp (fun _ => 1)
      (fun i => B * ENNReal.ofReal (cylindricalDyadicRadius H i) ^ α)
      (fun _ => ENNReal.one_ne_top) (fun i _ => hB i)
    simpa only [iSup_unique, one_mul, Fintype.card_unit, Nat.cast_one, ENNReal.one_rpow] using h
  calc
    _ ≤ eLpNorm (fun ω => ∑' i, Y i ω) (ENNReal.ofReal p) P := by
      refine eLpNorm_mono_enorm (Measurable.iSup hY).aestronglyMeasurable fun ω => ?_
      simp only [enorm_eq_self]
      exact iSup_le fun i => le_tsum (fun j => Y j ω) i
    _ ≤ _ := hsum
    _ = _ := tsum_cylindricalDyadicRadius_rpow hα B

variable [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The weighted short-lag estimates sum over all positive dyadic lags.
The continuous versions of the actual Wiener row norms agree on every overlap
on a single probability-one event (TeX 11593–11600). -/
theorem eventually_exists_covariantLollipop_weighted_dyadic_moment
    {W : Ω → ℝ → TestDual (OneFormVal 𝔤)} (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ {κ δ : ℝ}, 0 < κ → 0 ≤ δ → δ ≤ κ / 12 →
      ∃ C : ℝ, 0 < C ∧ ∀ {T H C_B : ℝ},
        0 < T → T ≤ 1 → 0 < H → H ≤ 1 → 1 ≤ C_B →
        ∀ (ϰ : ℝ) {B : ℝ → Torus2 → OneFormVal 𝔤},
          IsYMFlowOn S (Icc 0 (T + H)) B →
          lossFactor S C₀ ϰ (T + H) B ≤ ENNReal.ofReal (C_B * (T + H) ^ (-δ)) →
        ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
          IsCovHeatKernelCurv S S.bracket (T + H) B q →
        ∀ hW : IsCylindricalWiener 𝓕 P W,
          let Q := cylindricalDyadicBand H T
          let d := Module.finrank ℝ (OneFormVal 𝔤)
          ∃ (F : ∀ i, Q i → Torus2 → Fin d → cylindricalIntervalClosure (OneFormVal 𝔤))
            (Z : ∀ i, (Q i × Torus2) × Ω → ℝ),
            (∀ i a x j,
              (F i a x j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
                cylindricalKernelRowOn (fun u y => q u y (a.1.1 + a.1.2) x) j 0 a.1.2) ∧
            (∀ i, Measurable (Z i)) ∧ (∀ i ω, Continuous fun z => Z i (z, ω)) ∧
            (∀ i a x, (fun ω => Z i ((a, x), ω)) =ᵐ[P]
              fun ω => ‖hW.cylindricalVectorIntegral (F i a x) ω‖) ∧
            (∀ᵐ ω ∂P, ∀ i j (a : ↥(Q i ∩ Q j)) (x : Torus2),
              Z i ((⟨a.1, a.2.1⟩, x), ω) = Z j ((⟨a.1, a.2.2⟩, x), ω)) ∧
            let Y (ω : Ω) := ⨆ i, ⨆ z : Q i × Torus2,
              ENNReal.ofReal (z.1.1.1 ^ (κ / 2)) * ‖Z i (z, ω)‖ₑ
            Measurable Y ∧ ∀ p : ℝ, 2 ≤ p →
              eLpNorm Y (ENNReal.ofReal p) P ≤
                ENNReal.ofReal (C * √p * C_B * H ^ (κ / 4 + κ / 100)) := by
  classical
  filter_upwards [eventually_exists_covariantLollipop_weighted_shortLag_moment
    (P := P) (𝓕 := 𝓕) (W := W) S] with C₀ h
  intro κ δ hκ hδ hδκ
  obtain ⟨C, hC, hband⟩ := h hκ hδ hδκ
  let α := κ / 100
  have hα : 0 < α := by dsimp only [α]; positivity
  let r : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (-α)
  let G : ℝ≥0∞ := r * (1 - r)⁻¹
  have hr : r < 1 := ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hα)
  have hG : G ≠ ⊤ := ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hr.le)
    (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hr).ne')
  have hGle : G ≤ ENNReal.ofReal (G.toReal + 1) :=
    (ENNReal.ofReal_toReal hG).ge.trans
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))
  refine ⟨C * (G.toReal + 1), by positivity, ?_⟩
  intro T H C_B hT hT₁ hH hH₁ hCB ϰ B hB hLoss q hq hW Q d
  let R := cylindricalDyadicRadius H
  have hR (i : ℕ) : 0 < R i := cylindricalDyadicRadius_pos hH i
  choose F Z hF hZ hCont hEq hMom using fun i =>
    hband hT hT₁ (hR i) (two_mul_cylindricalDyadicRadius_le hH i) hH₁ hCB ϰ hB hLoss hq hW
  refine ⟨F, Z, hF, hZ, hCont, hEq, ?_, ?_⟩
  · refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    let A := ↥(Q i ∩ Q j) × Torus2
    let fi (z : A) : Q i × Torus2 := (⟨z.1.1, z.1.2.1⟩, z.2)
    let fj (z : A) : Q j × Torus2 := (⟨z.1.1, z.1.2.2⟩, z.2)
    have hfi : Continuous fi :=
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _).prodMk continuous_snd
    have hfj : Continuous fj :=
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _).prodMk continuous_snd
    have hpoint (z : A) : ∀ᵐ ω ∂P, Z i (fi z, ω) = Z j (fj z, ω) := by
      have hRow : F i (fi z).1 z.2 = F j (fj z).1 z.2 := by
        funext k
        exact Subtype.ext (Lp.ext ((hF i (fi z).1 z.2 k).trans (hF j (fj z).1 z.2 k).symm))
      filter_upwards [hEq i (fi z).1 z.2, hEq j (fj z).1 z.2] with ω hi hj
      change Z i (((fi z).1, z.2), ω) = Z j (((fj z).1, z.2), ω)
      rw [hi, hj, hRow]
    have hAll := ae_forall_eq_of_continuous_of_forall_ae_eq (ι := Unit) (P := P)
      (fun _ z ω => Z i (fi z, ω)) (fun _ z ω => Z j (fj z, ω))
      (fun _ ω => (hCont i ω).comp hfi) (fun _ ω => (hCont j ω).comp hfj) (fun _ z => hpoint z)
    filter_upwards [hAll] with ω hω a x
    exact hω () (a, x)
  · intro Y
    let Yband (i : ℕ) (ω : Ω) := ⨆ z : Q i × Torus2,
      ENNReal.ofReal (z.1.1.1 ^ (κ / 2)) * ‖Z i (z, ω)‖ₑ
    have hY (i : ℕ) : Measurable (Yband i) := (hMom i).1
    refine ⟨Measurable.iSup hY, fun p hp => ?_⟩
    let D := C * √p * C_B * H ^ (κ / 4)
    have hD : 0 ≤ D := by dsimp only [D]; positivity
    have hDb (i : ℕ) : eLpNorm (Yband i) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal D * ENNReal.ofReal (R i) ^ α := by
      rw [ENNReal.ofReal_rpow_of_nonneg (hR i).le hα.le, ← ENNReal.ofReal_mul hD]
      exact ((hMom i).2 p hp).trans_eq (by
        congr 1
        dsimp only [D, α]
        ring)
    calc
      _ ≤ ENNReal.ofReal D * ENNReal.ofReal H ^ α * G :=
        eLpNorm_iSup_le_of_cylindricalDyadicRadius_bound hY (one_le_two.trans hp) hα hDb
      _ ≤ ENNReal.ofReal D * ENNReal.ofReal H ^ α * ENNReal.ofReal (G.toReal + 1) := by
        gcongr
      _ = _ := by
        rw [ENNReal.ofReal_rpow_of_nonneg hH.le hα.le, ← ENNReal.ofReal_mul hD,
          ← ENNReal.ofReal_mul (mul_nonneg hD (Real.rpow_nonneg hH.le _))]
        congr 1
        rw [Real.rpow_add hH]
        dsimp only [D, α]
        ring

end YangMillsGlobal

end
