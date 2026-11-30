/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalHiggsLollipopPairingContinuity

import YangMillsGlobal.Stochastic.CylindricalHiggsLollipopRows
import YangMillsGlobal.Stochastic.CylindricalHiggsLollipopSpatialIncrements
import YangMillsGlobal.Stochastic.CylindricalHiggsLollipopTerminalVariation
import YangMillsGlobal.Stochastic.CylindricalKernelRectangleChaining
import YangMillsGlobal.Stochastic.CylindricalLollipopJointMoments

/-! # The outgoing Higgs pairing on a parabolic box -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {w : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}

/-- The actual outgoing Higgs scalar supremum on one dyadic lag box.
The aspect ratio depends on the starting interval only through its
length. This is the zeroth-order chaining step at TeX L11593–11659. -/
theorem eventually_exists_higgsLollipop_scalar_box_sup_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {κ T H a R : ℝ}, 0 < κ → κ < 1 → 0 < a → a < T →
        0 < R → 2 * R ≤ H → T + H ≤ 2 →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 (T + H)) B →
      ∀ {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (T + H) B K →
      let M := gronwallPertLoss S C₀ (T + H) B 2
      M ≠ ⊤ → ∀ (hW : IsCylindricalWiener 𝓕 P w) {u : Ω → ℝ → TestDual V},
      (∀ᵐ ω ∂P, IsContNegHolderOn (-κ) (Icc 0 T) (u ω)) →
      (∀ b ∈ Icc 0 T, ∀ (φ : testFunctions) (v : V),
        ∃ J : cylindricalIntervalClosure V,
          (J : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            covariantSpatialTestedRow K b ⇑(testComponentEmbedding v φ) ∧
          (fun ω => inner ℝ v (u ω b φ)) =ᵐ[P]
            (hW.noiseHiggs.cylindricalIntegration J : Ω → ℝ)) →
      ∀ p : ℝ, 2 ≤ p →
        let Q := (Icc a T × Icc R (2 * R)) × Torus2
        let Y (ω : Ω) := ⨆ z : Q, ‖pairKernel (u ω (z.1.1 : ℝ))
          (fun y => K (z.1.1 : ℝ) y ((z.1.1 : ℝ) + (z.1.2 : ℝ)) z.2)‖ₑ
        let L := Real.sqrt ((p + 2) * (Module.finrank ℝ V : ℝ) * C)
        let A := L * (Real.sqrt (Real.log (2 / R)) + 1 + M.toReal)
        let D := L * Real.sqrt (M.toReal * R⁻¹)
        let E := 4 * A * Real.sqrt 2 + D * Real.sqrt (2 * R)
        AEStronglyMeasurable Y P ∧ eLpNorm Y (ENNReal.ofReal p) P ≤
          (ENNReal.ofReal (((T - a) / R + 1) * ((2 * Real.pi + 1) ^ 2 / R))) ^ p⁻¹ *
            (ENNReal.ofReal E * (2 : ℝ≥0∞) ^ (4 / p) *
              (1 - (2 : ℝ≥0∞) ^ (4 / p - 1 / 2))⁻¹ + ENNReal.ofReal A) := by
  obtain ⟨C₁, hC₁, hPoint⟩ := exists_const_eLpNorm_higgsLollipop_outgoing_le
    (n := n) (𝔤 := 𝔤) (V := V) (P := P) (𝓕 := 𝓕) (w := w)
  obtain ⟨C₂, hC₂, hSame⟩ := exists_const_eLpNorm_sub_higgsLollipop_sameTerminal_le
    (n := n) (𝔤 := 𝔤) (V := V) (P := P) (𝓕 := 𝓕) (w := w)
  obtain ⟨C₄, hC₄, hSpatial⟩ := exists_eLpNorm_sub_higgsLollipop_spatialIncrement_le
    (P := P) (𝓕 := 𝓕) (w := w) S
  filter_upwards [eventually_exists_eLpNorm_sub_higgsLollipop_fixedStart_le
    (P := P) (𝓕 := 𝓕) (w := w) S] with C₀ h
  obtain ⟨hC₀, C₃, hC₃, hFixed⟩ := h
  let C := C₁ + C₂ + C₃ + C₄
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨hC₀, C, hC, ?_⟩
  intro κ T H a R hκ hκ₁ ha haT hR h2R hU B hB K hK M hM hW u hCont hTests
    p hp Q₀ Y L A D E
  have hC₁C : C₁ ≤ C := by dsimp only [C]; linarith
  have hC₂C : C₂ ≤ C := by dsimp only [C]; linarith
  have hC₃C : C₃ ≤ C := by dsimp only [C]; linarith
  have hC₄C : C₄ ≤ C := by dsimp only [C]; linarith
  have hR₁ : R ≤ 1 := by linarith
  have hp₁ := one_le_two.trans hp
  have hp₀ : 0 ≤ p + 2 := by linarith
  have hpENN : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp₁
  let d := (Module.finrank ℝ V : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hM₀ : 0 ≤ M.toReal := ENNReal.toReal_nonneg
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hCL {c : ℝ} (hc : c ≤ C) : √((p + 2) * d * c) ≤ L :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hc (mul_nonneg hp₀ hd))
  have hAlog : L * √(Real.log (2 / R)) ≤ A := by
    dsimp only [A]
    exact mul_le_mul_of_nonneg_left (by linarith) hL
  have hAL : L ≤ A := by
    dsimp only [A]
    nth_rw 1 [← mul_one L]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg (Real.log (2 / R))]) hL
  have hAM : L * M.toReal ≤ A := by
    dsimp only [A]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg (Real.log (2 / R))]) hL
  let Q := Icc R (2 * R) ×ˢ Icc (0 : ℝ) (T - a)
  let t (v : ℝ × ℝ) := a + v.2
  let τ (v : ℝ × ℝ) := t v + v.1
  let F (v : ℝ × ℝ) (x : Torus2) (ω : Ω) := pairKernel (u ω (t v))
    (fun y => K (t v) y (τ v) x)
  let X (v : ℝ × ℝ) (x : Torus2) (ω : Ω) := ‖F v x ω‖
  have ht (v : Q) : 0 < t v.1 := add_pos_of_pos_of_nonneg ha v.2.2.1
  have htT (v : Q) : t v.1 ≤ T := by dsimp only [t]; linarith [v.2.2.2]
  have htτ (v : Q) : t v.1 < τ v.1 := lt_add_of_pos_right _ (hR.trans_le v.2.1.1)
  have hτ (v : Q) : τ v.1 ≤ T + H :=
    add_le_add (htT v) (v.2.1.2.trans h2R)
  have hTmem (v : Q) : t v.1 ∈ Icc 0 T := ⟨(ht v).le, htT v⟩
  have hGap (v : Q) : τ v.1 - t v.1 = v.1.1 := add_sub_cancel_left _ _
  obtain ⟨Z₀, hZ₀m, hZ₀c, hZ₀⟩ := exists_measurable_higgsLollipop_pairing_on_box
    hκ hκ₁ ha haT.le hR h2R hB hK hW hCont hTests
  let toBox (v : Q × Torus2) : Q₀ :=
    ((⟨t v.1.1, le_add_of_nonneg_right v.1.2.2.1, htT v.1⟩, ⟨v.1.1.1, v.1.2.1⟩), v.2)
  have hMap : Continuous toBox := by
    have hV : Continuous (fun v : Q × Torus2 => (v.1.1 : ℝ × ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.add (continuous_snd.comp hV)).subtype_mk _).prodMk
      ((continuous_fst.comp hV).subtype_mk _) |>.prodMk continuous_snd
  have hSurj : Function.Surjective toBox := by
    intro z
    let v : Q := ⟨(z.1.2, (z.1.1 : ℝ) - a), z.1.2.property,
      sub_nonneg.mpr z.1.1.property.1, sub_le_sub_right z.1.1.property.2 _⟩
    refine ⟨(v, z.2), Prod.ext (Prod.ext (Subtype.ext ?_) rfl) rfl⟩
    change a + ((z.1.1 : ℝ) - a) = z.1.1
    ring
  let Z (v : (Q × Torus2) × Ω) := ‖Z₀ (toBox v.1, v.2)‖
  have hZm : Measurable Z :=
    (hZ₀m.comp ((hMap.measurable.comp measurable_fst).prodMk measurable_snd)).norm
  have hZc (ω : Ω) : Continuous fun v => Z (v, ω) := ((hZ₀c ω).comp hMap).norm
  have hZAe : ∀ᵐ ω ∂P, ∀ v : Q × Torus2, Z (v, ω) = X v.1.1 v.2 ω :=
    hZ₀.mono fun ω hω v => congrArg norm (hω (toBox v))
  have hFAe (v : Q) (x : Torus2) : AEStronglyMeasurable (F v.1 x) P := by
    have hm : Measurable (fun ω => Z₀ (toBox (v, x), ω)) :=
      hZ₀m.comp (measurable_const.prodMk measurable_id)
    exact hm.stronglyMeasurable.aestronglyMeasurable.congr
      (hZ₀.mono fun ω hω => hω (toBox (v, x)))
  have hNormInc (v z : Q) (x : Torus2) :
      eLpNorm (X v.1 x - X z.1 x) (ENNReal.ofReal p) P ≤
        eLpNorm (F v.1 x - F z.1 x) (ENNReal.ofReal p) P :=
    eLpNorm_mono ((hFAe v x).norm.sub (hFAe z x).norm) (fun ω => by
      change ‖‖F v.1 x ω‖ - ‖F z.1 x ω‖‖ ≤ ‖F v.1 x ω - F z.1 x ω‖
      rw [Real.norm_eq_abs]
      exact abs_norm_sub_norm_le _ _)
  have hPX (v : Q) (x : Torus2) :
      eLpNorm (X v.1 x) (ENNReal.ofReal p) P ≤ ENNReal.ofReal A := by
    change eLpNorm (fun ω => ‖F v.1 x ω‖) (ENNReal.ofReal p) P ≤ _
    rw [eLpNorm_norm _ (hFAe v x)]
    refine (hPoint S hB hK (ht v) (htτ v) (hτ v) ((hτ v).trans hU) x hW
      (hTests _ (hTmem v)) p hp).trans (ENNReal.ofReal_le_ofReal ?_)
    have hlog : Real.log (τ v.1 / (τ v.1 - t v.1)) ≤ Real.log (2 / R) := by
      rw [hGap v]
      have hτ₀ : 0 < τ v.1 := (ht v).trans (htτ v)
      exact Real.log_le_log (div_pos hτ₀ (hR.trans_le v.2.1.1))
        ((div_le_div_of_nonneg_right ((hτ v).trans hU) (hR.trans_le v.2.1.1).le).trans
          (div_le_div_of_nonneg_left zero_le_two hR v.2.1.1))
    calc
      _ ≤ √((p + 2) * d * C₁ * Real.log (2 / R)) := by
        apply Real.sqrt_le_sqrt
        simpa only [mul_assoc, d] using
          mul_le_mul_of_nonneg_left hlog (mul_nonneg (mul_nonneg hp₀ hd) hC₁.le)
      _ = √((p + 2) * d * C₁) * √(Real.log (2 / R)) :=
        Real.sqrt_mul (mul_nonneg (mul_nonneg hp₀ hd) hC₁.le) _
      _ ≤ _ := (mul_le_mul_of_nonneg_right (hCL hC₁C) (Real.sqrt_nonneg _)).trans hAlog
  have hTimeOrdered (v z : Q) (x : Torus2) (hle : v.1.1 ≤ z.1.1)
      (he : v.1.2 = z.1.2 ∨ v.1.1 + v.1.2 = z.1.1 + z.1.2) :
      eLpNorm (X z.1 x - X v.1 x) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (A * √(|z.1.1 - v.1.1| / R)) := by
    have hδ : 0 ≤ z.1.1 - v.1.1 := sub_nonneg.mpr hle
    let θ := (z.1.1 - v.1.1) / R
    have hθ : 0 ≤ θ := div_nonneg hδ hR.le
    have hθ₁ : θ ≤ 1 := (div_le_one hR).2 (by linarith [z.2.1.2, v.2.1.1])
    rw [abs_of_nonneg hδ]
    refine (hNormInc z v x).trans ?_
    rcases he with he | he
    · have htEq : t v.1 = t z.1 := congrArg (a + ·) he
      have hτle : τ v.1 ≤ τ z.1 := by dsimp only [τ]; rw [htEq]; exact add_le_add le_rfl hle
      have hComparable : τ z.1 - t z.1 ≤ 2 * (τ v.1 - t z.1) := by
        rw [← htEq, hGap v, htEq, hGap z]
        linarith [z.2.1.2, v.2.1.1]
      have hvGap : t z.1 < τ v.1 := htEq ▸ htτ v
      have hRatio : (τ z.1 - τ v.1) / (τ v.1 - t z.1) ≤ θ := by
        have hnum : τ z.1 - τ v.1 = z.1.1 - v.1.1 := by dsimp only [τ]; rw [htEq]; ring
        rw [hnum, ← htEq, hGap v]
        exact div_le_div_of_nonneg_left hδ hR v.2.1.1
      have hMom := hFixed hB hK hM (ht z) hvGap hτle (hτ z) ((hτ z).trans hU)
        hComparable x hW (hTests _ (hTmem z)) p hp
      have hEq : F z.1 x - F v.1 x = fun ω =>
          pairKernel (u ω (t z.1)) (fun y => K (t z.1) y (τ z.1) x) -
            pairKernel (u ω (t z.1)) (fun y => K (t z.1) y (τ v.1) x) := by
        funext ω
        simp only [Pi.sub_apply, F, htEq]
      rw [hEq]
      refine hMom.trans (ENNReal.ofReal_le_ofReal ?_)
      have hFac : √(p + 2) * √(d * C₃) ≤ L := by
        rw [← Real.sqrt_mul hp₀, ← mul_assoc]
        exact hCL hC₃C
      have hθsqrt : θ ≤ √θ :=
        Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_right hθ hθ₁)
      calc
        _ = (√(p + 2) * √(d * C₃)) *
            (M.toReal * ((τ z.1 - τ v.1) / (τ v.1 - t z.1))) := by ring
        _ ≤ L * (M.toReal * θ) :=
          mul_le_mul hFac (mul_le_mul_of_nonneg_left hRatio ENNReal.toReal_nonneg)
            (by positivity) hL
        _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul hAM hθsqrt hθ hA
    · have hEqτ : τ v.1 = τ z.1 := by
        dsimp only [τ, t]
        linarith
      have hDiff : t v.1 - t z.1 = z.1.1 - v.1.1 := by dsimp only [t]; linarith
      have htz : t z.1 ≤ t v.1 := by linarith
      have hRatio : (t v.1 - t z.1) / (τ v.1 - t v.1) ≤ θ := by
        rw [hDiff, hGap v]
        exact div_le_div_of_nonneg_left hδ hR v.2.1.1
      have hMom := hSame S hB hK (ht z) htz (htτ v) (hτ v) ((hτ v).trans hU)
        x hW (Ψ := fun t ω => u ω t) (fun b hb => by
          rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using hb :
            b = t z.1 ∨ b = t v.1) with rfl | rfl
          · exact hTests _ (hTmem z)
          · exact hTests _ (hTmem v)) p hp
      rw [eLpNorm_sub_comm]
      have hEq : F v.1 x - F z.1 x = fun ω =>
          pairKernel (u ω (t v.1)) (fun y => K (t v.1) y (τ v.1) x) -
            pairKernel (u ω (t z.1)) (fun y => K (t z.1) y (τ v.1) x) := by
        funext ω
        simp only [Pi.sub_apply, F, ← hEqτ]
      rw [hEq]
      refine hMom.trans (ENNReal.ofReal_le_ofReal ?_)
      calc
        _ ≤ √((p + 2) * d * C₂ * θ) := by
          apply Real.sqrt_le_sqrt
          simpa only [mul_assoc, d] using mul_le_mul_of_nonneg_left hRatio
            (mul_nonneg (mul_nonneg hp₀ hd) hC₂.le)
        _ = √((p + 2) * d * C₂) * √θ :=
          Real.sqrt_mul (mul_nonneg (mul_nonneg hp₀ hd) hC₂.le) _
        _ ≤ _ := mul_le_mul_of_nonneg_right ((hCL hC₂C).trans hAL) (Real.sqrt_nonneg _)
  have hTemporal (v z : Q) (x : Torus2) :
      eLpNorm (X v.1 x - X z.1 x) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (4 * A * √(min ((|v.1.1 - z.1.1| + |v.1.2 - z.1.2|) / R) 1)) := by
    apply eLpNorm_sub_le_of_heatRectangle_directions (fun v => X v x) hp₁ hR hA
      (fun v hv => hPX ⟨v, hv⟩ x) _ v v.2 z z.2
    intro v hv z hz he
    rcases le_total v.1 z.1 with hle | hle
    · rw [eLpNorm_sub_comm, abs_sub_comm]
      exact hTimeOrdered ⟨v, hv⟩ ⟨z, hz⟩ x hle he
    · exact hTimeOrdered ⟨z, hz⟩ ⟨v, hv⟩ x hle
        (he.elim (fun h => .inl h.symm) (fun h => .inr h.symm))
  have hSpace (v : Q) (x y : Fin 2 → ℝ) :
      eLpNorm (X v.1 (torusProj x) - X v.1 (torusProj y)) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (D * √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)) := by
    let δ := x - y
    let J := (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2
    have hJ : 0 ≤ J := by dsimp only [J]; positivity
    have he : y + δ = x := by dsimp only [δ]; abel
    have hMom := (hSpatial hC₀ hB hK hM (ht v) (htτ v) (hτ v) ((hτ v).trans hU)
      y δ hW (hTests _ (hTmem v)) p hp).2
    dsimp only at hMom
    rw [he, hGap v] at hMom
    refine hMom.trans (ENNReal.ofReal_le_ofReal ?_)
    have hInv : (v.1.1)⁻¹ ≤ R⁻¹ := inv_anti₀ hR v.2.1.1
    have hBase : 0 ≤ (p + 2) * d * C * (M.toReal * R⁻¹) := by positivity
    calc
      _ ≤ √((p + 2) * d * C * (M.toReal * R⁻¹) * J) := by
        apply Real.sqrt_le_sqrt
        have hCM : C₄ * M.toReal ≤ C * M.toReal :=
          mul_le_mul_of_nonneg_right hC₄C ENNReal.toReal_nonneg
        have h := mul_le_mul hCM hInv
          (inv_nonneg.mpr (hR.trans_le v.2.1.1).le) (mul_nonneg hC.le ENNReal.toReal_nonneg)
        simpa only [δ, Pi.sub_apply, J, d, mul_assoc, mul_left_comm, mul_comm] using
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hJ) (mul_nonneg hp₀ hd)
      _ = _ := by
        rw [Real.sqrt_mul hBase, Real.sqrt_mul (mul_nonneg (mul_nonneg hp₀ hd) hC.le)]
  have hJoint (v z : Q) (x y : Fin 2 → ℝ) :
      eLpNorm (X v.1 (torusProj x) - X z.1 (torusProj y)) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal
          (4 * A * √(min ((|v.1.1 - z.1.1| + |v.1.2 - z.1.2|) / R) 1) +
            D * √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)) := by
    rw [show X v.1 (torusProj x) - X z.1 (torusProj y) =
      (X v.1 (torusProj y) - X z.1 (torusProj y)) +
        (X v.1 (torusProj x) - X v.1 (torusProj y)) by abel]
    exact (eLpNorm_add_le hpENN).trans
      ((add_le_add (hTemporal v z (torusProj y)) (hSpace v x y)).trans_eq
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm)
  have hZpoint (v : Q) (x : Torus2) :
      eLpNorm (fun ω => Z ((v, x), ω)) (ENNReal.ofReal p) P ≤ ENNReal.ofReal A := by
    rw [eLpNorm_congr_ae (hZAe.mono fun ω hω => hω (v, x))]
    exact hPX v x
  have hZinc (v z : Q) (x y : Fin 2 → ℝ) :
      eLpNorm (fun ω => Z ((v, torusProj x), ω) - Z ((z, torusProj y), ω))
        (ENNReal.ofReal p) P ≤
        ENNReal.ofReal
          (4 * A * √(min ((|v.1.1 - z.1.1| + |v.1.2 - z.1.2|) / R) 1) +
            D * √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)) := by
    have hEq : (fun ω => Z ((v, torusProj x), ω) - Z ((z, torusProj y), ω)) =ᵐ[P]
        X v.1 (torusProj x) - X z.1 (torusProj y) :=
      hZAe.mono fun ω hω => by
        change Z ((v, torusProj x), ω) - Z ((z, torusProj y), ω) =
          X v.1 (torusProj x) ω - X z.1 (torusProj y) ω
        rw [hω (v, torusProj x), hω (z, torusProj y)]
    rw [eLpNorm_congr_ae hEq]
    exact hJoint v z x y
  obtain ⟨hYmeas, hYbound⟩ := eLpNorm_iSup_lollipop_scalar_parabolicBoxes_le
    hR hR₁ (sub_pos.mpr haT) hp₁ hA hD rfl Z hZm hZc hZpoint hZinc
  have hY : (fun ω => ⨆ v : Q × Torus2, ‖Z (v, ω)‖ₑ) =ᵐ[P] Y := by
    filter_upwards [hZAe] with ω hω
    dsimp only [Y]
    rw [← hSurj.iSup_comp]
    apply iSup_congr
    intro v
    rw [hω v]
    change ‖‖F v.1.1 v.2 ω‖‖ₑ = ‖F v.1.1 v.2 ω‖ₑ
    rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact ⟨hYmeas.congr hY, (eLpNorm_congr_ae hY.symm).le.trans hYbound⟩

end YangMillsGlobal

end
