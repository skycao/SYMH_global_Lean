/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalLollipopCovariantMoments
public import YangMillsGlobal.Stochastic.CylindricalLollipopTerminalVariation

import Mathlib.Topology.Order.ProjIcc
import YangMillsGlobal.Stochastic.CylindricalKernelChaining
import YangMillsGlobal.Stochastic.CylindricalKernelContinuousModification
import YangMillsGlobal.Stochastic.CylindricalKernelRectangleChaining
import YangMillsGlobal.Stochastic.CylindricalKernelRectangleDirections

/-! # The covariant lollipop rows on a heat rectangle -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace YangMillsGlobal

private theorem exists_continuous_heatRectangle_cylindricalVectorIntegral
    {Ω Y : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Y}
    (hW : IsCylindricalWiener 𝓕 P W) {R T A : ℝ} (hR : 0 < R) (hT : 0 < T) (hA : 0 ≤ A)
    {Q : Set (ℝ × ℝ)} (hQ : Q = Icc R (2 * R) ×ˢ Icc (0 : ℝ) T)
    (F : Q → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    (hPoint : ∀ a, Real.sqrt (∑ j, ‖F a j‖ ^ 2) ≤ A)
    (hDir : ∀ a b : Q, (a.1.2 = b.1.2 ∨ a.1.1 + a.1.2 = b.1.1 + b.1.2) →
      Real.sqrt (∑ j, ‖F a j - F b j‖ ^ 2) ≤ A * Real.sqrt (|a.1.1 - b.1.1| / R)) :
    ∃ Z : (ℝ × ℝ) × Ω → Y, Measurable Z ∧
      (∀ ω, Continuous fun p => Z (p, ω)) ∧
      ∀ a : Q, (fun ω => Z (a, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (F a) := by
  classical
  subst Q
  let Q := Icc R (2 * R) ×ˢ Icc (0 : ℝ) T
  let d := Module.finrank ℝ Y
  let L := PiLp 2 (fun _ : Fin d => cylindricalIntervalClosure Y)
  let f (a : ℝ × ℝ) : L := if ha : a ∈ Q then WithLp.toLp 2 (F ⟨a, ha⟩) else 0
  have hf (a : Q) : f a = WithLp.toLp 2 (F a) := dite_eq_left a.2
  have hNorm (a : Q) : dist (f a) 0 = Real.sqrt (∑ j, ‖F a j‖ ^ 2) := by
    rw [dist_zero_right, hf, PiLp.norm_eq_of_L2]
  have hDist (a b : Q) : dist (f a) (f b) = Real.sqrt (∑ j, ‖F a j - F b j‖ ^ 2) := by
    rw [hf, hf, PiLp.dist_eq_of_L2]
    simp only [dist_eq_norm]
  have hPairs (a b : Q) : Real.sqrt (∑ j, ‖F a j - F b j‖ ^ 2) ≤
      4 * A * Real.sqrt (min ((|a.1.1 - b.1.1| + |a.1.2 - b.1.2|) / R) 1) := by
    rw [← hDist]
    apply rectangle_directions_holder f 0 hR hA _ _ _ (a : ℝ × ℝ) a.2 (b : ℝ × ℝ) b.2
    · intro a ha
      rw [show dist (f a) 0 = _ from hNorm ⟨a, ha⟩]
      exact hPoint ⟨a, ha⟩
    · intro a ha b hb he
      rw [show dist (f a) (f b) = _ from hDist ⟨a, ha⟩ ⟨b, hb⟩]
      exact hDir ⟨a, ha⟩ ⟨b, hb⟩ (.inl he)
    · intro a ha b hb he
      rw [show dist (f a) (f b) = _ from hDist ⟨a, ha⟩ ⟨b, hb⟩]
      exact hDir ⟨a, ha⟩ ⟨b, hb⟩ (.inr he)
  let B := Fin 2 → unitInterval
  let chart (x : B) : Q :=
    ⟨(R + R * (x 0 : ℝ), T * (x 1 : ℝ)),
      ⟨le_add_of_nonneg_right (mul_nonneg hR.le (x 0).2.1), by
        have h := mul_le_mul_of_nonneg_left (x 0).2.2 hR.le
        linarith⟩,
      ⟨mul_nonneg hT.le (x 1).2.1, mul_le_of_le_one_right hT.le (x 1).2.2⟩⟩
  let inv (p : ℝ × ℝ) : B := ![projIcc 0 1 zero_le_one ((p.1 - R) / R),
    projIcc 0 1 zero_le_one (p.2 / T)]
  have hInvCont : Continuous inv := by
    apply continuous_pi
    intro j
    fin_cases j
    · change Continuous fun p : ℝ × ℝ => projIcc 0 1 zero_le_one ((p.1 - R) / R)
      exact continuous_projIcc.comp ((continuous_fst.sub continuous_const).div_const R)
    · change Continuous fun p : ℝ × ℝ => projIcc 0 1 zero_le_one (p.2 / T)
      exact continuous_projIcc.comp (continuous_snd.div_const T)
  have hInv (a : Q) : chart (inv a) = a := by
    have h₀ : (a.1.1 - R) / R ∈ unitInterval :=
      ⟨div_nonneg (sub_nonneg.mpr a.2.1.1) hR.le,
        (div_le_one hR).2 (by linarith [a.2.1.2])⟩
    have h₁ : a.1.2 / T ∈ unitInterval :=
      ⟨div_nonneg a.2.2.1 hT.le, (div_le_one hT).2 a.2.2.2⟩
    apply Subtype.ext
    apply Prod.ext
    · change R + R * (projIcc 0 1 zero_le_one ((a.1.1 - R) / R) : ℝ) = a.1.1
      rw [projIcc_of_mem _ h₀]
      change R + R * ((a.1.1 - R) / R) = a.1.1
      field_simp [hR.ne']
      ring
    · change T * (projIcc 0 1 zero_le_one (a.1.2 / T) : ℝ) = a.1.2
      rw [projIcc_of_mem _ h₁]
      change T * (a.1.2 / T) = a.1.2
      field_simp [hT.ne']
  have hChartDist (x y : B) :
      |(chart x).1.1 - (chart y).1.1| + |(chart x).1.2 - (chart y).1.2| ≤ (R + T) * dist x y := by
    have hcoord (j : Fin 2) : |(x j : ℝ) - (y j : ℝ)| ≤ dist x y := by
      simpa only [Subtype.dist_eq, Real.dist_eq] using dist_le_pi_dist x y j
    change |(R + R * (x 0 : ℝ)) - (R + R * (y 0 : ℝ))| +
      |T * (x 1 : ℝ) - T * (y 1 : ℝ)| ≤ _
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← mul_sub, abs_mul, abs_mul,
      abs_of_nonneg hR.le, abs_of_nonneg hT.le, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hcoord 0) hR.le)
      (mul_le_mul_of_nonneg_left (hcoord 1) hT.le)
  let C := 4 * A * Real.sqrt ((R + T) / R)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hRow (x y : B) : Real.sqrt (∑ j, ‖F (chart x) j - F (chart y) j‖ ^ 2) ≤
      C * dist x y ^ (1 / 2 : ℝ) := by
    refine (hPairs (chart x) (chart y)).trans ?_
    have hDistance : min ((|(chart x).1.1 - (chart y).1.1| +
        |(chart x).1.2 - (chart y).1.2|) / R) 1 ≤ (R + T) * dist x y / R :=
      (min_le_left _ _).trans (div_le_div_of_nonneg_right (hChartDist x y) hR.le)
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hDistance) (by positivity)).trans_eq ?_
    rw [show (R + T) * dist x y / R = ((R + T) / R) * dist x y by ring,
      Real.sqrt_mul (div_nonneg (add_nonneg hR.le hT.le) hR.le), Real.sqrt_eq_rpow (dist x y)]
    dsimp only [C]
    exact (mul_assoc _ _ _).symm
  obtain ⟨Z, hZ, hCont, hAe⟩ := hW.exists_continuous_modification_unitBox_cylindricalVectorIntegral
    2 (fun x => F (chart x)) (by norm_num : (0 : ℝ) < 1 / 2) hC hRow
  refine ⟨fun a => Z (inv a.1, a.2),
    hZ.comp ((hInvCont.measurable.comp measurable_fst).prodMk measurable_snd),
    fun ω => (hCont ω).comp hInvCont, fun a => ?_⟩
  simpa only [hInv a] using hAe (inv a)

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The point and both directional estimates hold for one family of actual
covariant lollipop rows, with the horizon `T + 2 * R ≤ U ≤ 2`.
TeX L11605–11658, at each fixed spatial point. -/
theorem eventually_exists_covariantLollipop_rows_directions (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧ ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {U T R : ℝ}, 0 < R → 0 ≤ T → T + 2 * R ≤ U → U ≤ 2 →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 U) B →
      twoFormL1LinfNorm (fun r => curvature S (B r)) 0 U ≠ ⊤ →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket U B q →
      let M := gronwallPertLoss S C₀ U B 2
      let Q := Icc R (2 * R) ×ˢ Icc (0 : ℝ) T
      let d := Module.finrank ℝ (OneFormVal 𝔤)
      let K := Real.sqrt d * lollipopRowGronwallFactor S B U * Real.sqrt C₁
      let A := K * (Real.sqrt (Real.log (2 / R)) + 1) + Real.sqrt ((d : ℝ) * C₂) * M.toReal
      M ≠ ⊤ → ∃ F : Q → Torus2 → Fin d → cylindricalIntervalClosure (OneFormVal 𝔤),
        (∀ a x j, (F a x j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn (fun u y => q u y (a.1.1 + a.1.2) x) j 0 a.1.2) ∧
        (∀ a x, Real.sqrt (∑ j, ‖F a x j‖ ^ 2) ≤ A) ∧
        ∀ a b : Q, (a.1.2 = b.1.2 ∨ a.1.1 + a.1.2 = b.1.1 + b.1.2) → ∀ x,
          Real.sqrt (∑ j, ‖F a x j - F b x j‖ ^ 2) ≤ A * Real.sqrt (|a.1.1 - b.1.1| / R) := by
  obtain ⟨C₁, hC₁, hRows⟩ := exists_covariantLollipop_rows_and_trace_bounds
    (n := n) (𝔤 := 𝔤) (V := V)
  filter_upwards [eventually_exists_norm_sq_cylindricalLollipop_horizontal_le S] with C₀ h
  obtain ⟨hC₀, C₂, hC₂, hHor⟩ := h
  refine ⟨hC₀, C₁, C₂, hC₁, hC₂, ?_⟩
  intro U T R hR hT hS hU B hB hH q hq M Q d K A hM
  obtain ⟨F, hF, hPoint, hDiag⟩ := hRows S hR hT hS hU hB hH hq
  let K₂ := Real.sqrt ((d : ℝ) * C₂) * M.toReal
  have hK : 0 ≤ K := mul_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)) (Real.sqrt_nonneg _)
  have hK₂ : 0 ≤ K₂ := mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg
  have hKLog : 0 ≤ K * Real.sqrt (Real.log (2 / R)) := mul_nonneg hK (Real.sqrt_nonneg _)
  have hAeq : A = K * Real.sqrt (Real.log (2 / R)) + K + K₂ := by
    dsimp only [A, K₂]
    rw [mul_add, mul_one]
  have hKle : K ≤ A := by rw [hAeq]; linarith only [hKLog, hK₂]
  have hK₂le : K₂ ≤ A := by rw [hAeq]; linarith only [hKLog, hK]
  refine ⟨F, hF, fun a x => (hPoint a x).trans ?_, ?_⟩
  · rw [hAeq]
    linarith only [hK, hK₂]
  have hOrdered (a b : Q) (hab : a.1.1 ≤ b.1.1) (ht : a.1.2 = b.1.2) (x : Torus2) :
      Real.sqrt (∑ j, ‖F a x j - F b x j‖ ^ 2) ≤ A * Real.sqrt (|a.1.1 - b.1.1| / R) := by
    let δ := b.1.1 - a.1.1
    let t := a.1.2
    let u := a.1.1 + t
    let v := b.1.1 + t
    have hδ : 0 ≤ δ := sub_nonneg.mpr hab
    have hu : t < u := by dsimp only [u]; linarith [a.2.1.1]
    have huv : u ≤ v := add_le_add hab le_rfl
    have hvU : v ≤ U := by dsimp only [v, t]; linarith [b.2.1.2, a.2.2.2]
    have hComp : v - t ≤ 2 * (u - t) := by dsimp only [u, v]; linarith [a.2.1.1, b.2.1.2]
    have hRatio : (v - u) / (u - t) = δ / a.1.1 := by
      dsimp only [v, u, δ]
      rw [add_sub_add_right_eq_sub, add_sub_cancel_right]
    have hRel : δ / a.1.1 ≤ Real.sqrt (δ / R) := by
      have hμ : 0 ≤ δ / R := div_nonneg hδ hR.le
      have hμ₁ : δ / R ≤ 1 := (div_le_one hR).2 (by dsimp only [δ]; linarith [a.2.1.1, b.2.1.2])
      have hμSq : (δ / R) ^ 2 ≤ δ / R := by
        rw [sq]
        exact mul_le_of_le_one_right hμ hμ₁
      exact (div_le_div_of_nonneg_left hδ hR a.2.1.1).trans (Real.le_sqrt_of_sq_le hμSq)
    have hRank : 0 ≤ (d : ℝ) * C₂ := mul_nonneg (Nat.cast_nonneg _) hC₂.le
    have hs : (∑ j, ‖F a x j - F b x j‖ ^ 2) ≤
        (d : ℝ) * C₂ * (M.toReal * (δ / a.1.1)) ^ 2 := by
      calc
        _ ≤ ∑ _j : Fin d, C₂ * M.toReal ^ 2 * (δ / a.1.1) ^ 2 := by
          apply Finset.sum_le_sum
          intro j _
          have hRep : (F b x j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
              cylindricalKernelRowOn (fun r y => q r y v x) j 0 t := by
            simpa only [v, t, ← ht] using hF b x j
          rw [norm_sub_rev, ← hRatio]
          exact hHor hB hq hM a.2.2.1 hu huv hvU (hvU.trans hU) hComp x j
            (F b x j) (F a x j) hRep (hF a x j)
        _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
    have hδEq : |a.1.1 - b.1.1| = δ := by dsimp only [δ]; rw [abs_sub_comm, abs_of_nonneg hδ]
    rw [hδEq]
    calc
      _ ≤ Real.sqrt ((d : ℝ) * C₂ * (M.toReal * (δ / a.1.1)) ^ 2) := Real.sqrt_le_sqrt hs
      _ = K₂ * (δ / a.1.1) := by
        rw [Real.sqrt_mul hRank, Real.sqrt_sq
          (mul_nonneg ENNReal.toReal_nonneg (div_nonneg hδ (hR.le.trans a.2.1.1)))]
        dsimp only [K₂]
        ring
      _ ≤ K₂ * Real.sqrt (δ / R) := mul_le_mul_of_nonneg_left hRel hK₂
      _ ≤ _ := mul_le_mul_of_nonneg_right hK₂le (Real.sqrt_nonneg _)
  intro a b h x
  rcases h with ht | hτ
  · rcases le_total a.1.1 b.1.1 with h | h
    · exact hOrdered a b h ht x
    · simpa only [norm_sub_rev (F b x _) (F a x _), abs_sub_comm b.1.1 a.1.1] using
        hOrdered b a h ht.symm x
  · exact (hDiag a b hτ x).trans (mul_le_mul_of_nonneg_right hKle (Real.sqrt_nonneg _))

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}

/-- At each fixed spatial position, a common version of the actual covariant
lollipop is continuous in time and smoothing lag and has the heat-rectangle
supremum estimate used for TeX L11593–11605. -/
theorem eventually_exists_covariantLollipop_heatRectangle_sup_le
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)] (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧ ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {U T R : ℝ}, 0 < R → 0 < T → T + 2 * R ≤ U → U ≤ 2 →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 U) B →
      twoFormL1LinfNorm (fun r => curvature S (B r)) 0 U ≠ ⊤ →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket U B q →
      let M := gronwallPertLoss S C₀ U B 2
      let Q := Icc R (2 * R) ×ˢ Icc (0 : ℝ) T
      let d := Module.finrank ℝ (OneFormVal 𝔤)
      let K := Real.sqrt d * lollipopRowGronwallFactor S B U * Real.sqrt C₁
      let A := K * (Real.sqrt (Real.log (2 / R)) + 1) + Real.sqrt ((d : ℝ) * C₂) * M.toReal
      M ≠ ⊤ → ∀ (hW : IsCylindricalWiener 𝓕 P W),
      ∃ F : Q → Torus2 → Fin d → cylindricalIntervalClosure (OneFormVal 𝔤),
        (∀ a x j, (F a x j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn (fun u y => q u y (a.1.1 + a.1.2) x) j 0 a.1.2) ∧
        ∀ x : Torus2, ∃ Z : (ℝ × ℝ) × Ω → OneFormVal 𝔤, Measurable Z ∧
          (∀ z, Continuous fun a => Z (a, z)) ∧
          (∀ a : Q, (fun z => Z (a, z)) =ᵐ[P] hW.cylindricalVectorIntegral (F a x)) ∧
          ∀ p : ℝ, 2 ≤ p →
            let Y (z : Ω) := ⨆ a : Q, ‖Z (a, z)‖ₑ
            let Aₚ := Real.sqrt (p + 2) * A
            AEStronglyMeasurable Y P ∧ eLpNorm Y (ENNReal.ofReal p) P ≤
              (ENNReal.ofReal (T / R + 1)) ^ p⁻¹ *
                (ENNReal.ofReal (4 * Aₚ * Real.sqrt 2) * (2 : ℝ≥0∞) ^ (2 / p) *
                  (1 - (2 : ℝ≥0∞) ^ (2 / p - 1 / 2))⁻¹ + ENNReal.ofReal Aₚ) := by
  classical
  filter_upwards [eventually_exists_covariantLollipop_rows_directions S] with C₀ h
  obtain ⟨hC₀, C₁, C₂, hC₁, hC₂, hRows⟩ := h
  refine ⟨hC₀, C₁, C₂, hC₁, hC₂, ?_⟩
  intro U T R hR hT hS hU B hB hH q hq M Q d K A hM hW
  obtain ⟨F, hF, hPoint, hDir⟩ := hRows hR hT.le hS hU hB hH hq hM
  have hGron : 0 ≤ lollipopRowGronwallFactor S B U := Real.exp_nonneg _
  have hA : 0 ≤ A := by dsimp only [A, K]; positivity
  refine ⟨F, hF, fun x => ?_⟩
  obtain ⟨Z, hZ, hCont, hAe⟩ := exists_continuous_heatRectangle_cylindricalVectorIntegral
    hW hR hT hA rfl (fun a => F a x) (fun a => hPoint a x) (fun a b he => hDir a b he x)
  refine ⟨Z, hZ, hCont, hAe, fun p hp => ?_⟩
  let X (a : ℝ × ℝ) (z : Ω) :=
    if ha : a ∈ Q then hW.cylindricalVectorIntegral (F ⟨a, ha⟩ x) z else 0
  have hX (a : Q) : X a = hW.cylindricalVectorIntegral (F a x) :=
    funext fun z => dite_eq_left a.2
  have hAₚ : 0 ≤ Real.sqrt (p + 2) * A := mul_nonneg (Real.sqrt_nonneg _) hA
  refine eLpNorm_iSup_heatRectangle_le X (fun a z => Z (a, z)) (one_le_two.trans hp) hR hT hAₚ
    (Eventually.of_forall fun z => (hCont z).continuousOn) ?_ ?_ ?_
  · intro a ha
    rw [show X a = _ from hX ⟨a, ha⟩]
    exact hAe ⟨a, ha⟩
  · intro a ha
    rw [show X a = _ from hX ⟨a, ha⟩]
    have hTrace : Real.sqrt (∑ j, ‖F ⟨a, ha⟩ x j - 0‖ ^ 2) ≤ A := by
      simpa only [sub_zero] using hPoint ⟨a, ha⟩ x
    have hEq : (fun z => hW.cylindricalVectorIntegral (F ⟨a, ha⟩ x) z -
        hW.cylindricalVectorIntegral (fun _ => 0) z) =ᵐ[P]
        hW.cylindricalVectorIntegral (F ⟨a, ha⟩ x) := by
      filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P)] with z hz
      have h₀ : hW.cylindricalVectorIntegral (fun _ => 0) z = 0 := by
        simp only [IsCylindricalWiener.cylindricalVectorIntegral, map_zero, hz, Pi.zero_apply,
          zero_smul, Finset.sum_const_zero]
      rw [h₀, sub_zero]
    exact (eLpNorm_congr_ae hEq).ge.trans
      (hW.eLpNorm_sub_cylindricalVectorIntegral_le_of_rowBound _ _ hp hTrace)
  · intro a ha b hb he
    rw [show X a = _ from hX ⟨a, ha⟩, show X b = _ from hX ⟨b, hb⟩]
    have hBound : Real.sqrt (∑ j, ‖F ⟨a, ha⟩ x j - F ⟨b, hb⟩ x j‖ ^ 2) ≤
        A * Real.sqrt (|a.1 - b.1| / R) := hDir ⟨a, ha⟩ ⟨b, hb⟩ he x
    rw [mul_assoc]
    exact hW.eLpNorm_sub_cylindricalVectorIntegral_le_of_rowBound
      (F ⟨a, ha⟩ x) (F ⟨b, hb⟩ x) hp hBound

end YangMillsGlobal

end
