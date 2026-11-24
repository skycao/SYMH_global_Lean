module

public import YangMillsGlobal.Stochastic.CylindricalTestedTerminalEndpoints

import YangMillsGlobal.Stochastic.CylindricalKernelChaining
import YangMillsGlobal.Stochastic.CylindricalKernelContinuousVersion
import YangMillsGlobal.Stochastic.CylindricalKernelLollipopBase

/-! # Time chaining for a flat-tested curvature lag band

The same continuous cylindrical version gives a supremum increment bound
on every subinterval of the closed time slab. -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace YangMillsGlobal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A Lipschitz path of deterministic cylindrical rows has one continuous
version with centered supremum moments on every positive-length subinterval. -/
theorem IsCylindricalWiener.exists_continuous_modification_and_eLpNorm_iSup_Icc_sub_le
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Y}
    (hW : IsCylindricalWiener 𝓕 P W) {T : ℝ} (hT : 0 ≤ T)
    (F : Icc (0 : ℝ) T → cylindricalIntervalClosure Y) {L : ℝ} (hL : 0 ≤ L)
    (hF : ∀ s t, ‖F s - F t‖ ≤ L * |(s : ℝ) - (t : ℝ)|) :
    ∃ V : Icc (0 : ℝ) T × Ω → ℝ, Measurable V ∧
      (∀ ω, Continuous (fun t => V (t, ω))) ∧
      (∀ t, (fun ω => V (t, ω)) =ᵐ[P] (hW.cylindricalIntegration (F t) : Ω → ℝ)) ∧
      ∀ (a b : Icc (0 : ℝ) T), a < b → ∀ p : ℝ, 2 ≤ p →
        let U (ω : Ω) := ⨆ t : Icc a b, ‖V (t.1, ω) - V (a, ω)‖ₑ
        AEStronglyMeasurable U P ∧
          eLpNorm U (ENNReal.ofReal p) P ≤
            ENNReal.ofReal (Real.sqrt (p + 2) * (L * ((b : ℝ) - (a : ℝ)))) *
              (2 : ℝ≥0∞) ^ (1 / p) * (1 - (2 : ℝ≥0∞) ^ (1 / p - 1))⁻¹ := by
  have hLip : LipschitzWith (⟨L, hL⟩ : ℝ≥0) F := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    change dist (F s) (F t) ≤ L * |(s : ℝ) - (t : ℝ)|
    rw [dist_eq_norm]
    exact hF s t
  obtain ⟨V, hV, hVc, hVe⟩ := hW.exists_continuous_modification_cylindricalIntegration hT F
    (by norm_num : (0 : ℝ≥0) < 1) hLip.holderWith
  refine ⟨V, hV, hVc, hVe, fun a b hab p hp => ?_⟩
  let d := (b : ℝ) - (a : ℝ)
  have hd : 0 < d := sub_pos.mpr hab
  let D := Fin 1 → unitInterval
  let f (x : D) := (a : ℝ) + d * (x 0 : ℝ)
  have hf₀ (x : D) : (a : ℝ) ≤ f x := le_add_of_nonneg_right (mul_nonneg hd.le (x 0).2.1)
  have hf₁ (x : D) : f x ≤ (b : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (x 0).2.2 hd.le
    dsimp only [f, d] at h ⊢
    linarith
  let g (x : D) : Icc (0 : ℝ) T := ⟨f x, a.2.1.trans (hf₀ x), (hf₁ x).trans b.2.2⟩
  let chart (x : D) : Icc a b := ⟨g x, hf₀ x, hf₁ x⟩
  have hgc : Continuous g :=
    (continuous_const.add
      ((continuous_subtype_val.comp (continuous_apply 0)).const_mul d)).subtype_mk _
  have hCover : Function.Surjective chart := by
    intro t
    have ht₀ : (a : ℝ) ≤ (t.1 : ℝ) := t.2.1
    have ht₁ : (t.1 : ℝ) ≤ (b : ℝ) := t.2.2
    let x : unitInterval := ⟨((t.1 : ℝ) - (a : ℝ)) / d,
      div_nonneg (sub_nonneg.mpr ht₀) hd.le,
      (div_le_one₀ hd).mpr (sub_le_sub_right ht₁ _)⟩
    refine ⟨fun _ => x, Subtype.ext (Subtype.ext ?_)⟩
    change (a : ℝ) + d * (((t.1 : ℝ) - (a : ℝ)) / d) = (t.1 : ℝ)
    rw [mul_div_left_comm, div_self hd.ne', mul_one]
    ring
  let o : D := fun _ => 0
  have hgo : g o = a := Subtype.ext (by simp [g, f, o])
  have hdist (s t : D) : |(g s : ℝ) - (g t : ℝ)| ≤ d * dist s t := by
    change |f s - f t| ≤ _
    rw [show f s - f t = d * ((s 0 : ℝ) - (t 0 : ℝ)) by dsimp only [f]; ring,
      abs_mul, abs_of_nonneg hd.le]
    refine mul_le_mul_of_nonneg_left ?_ hd.le
    simpa only [Subtype.dist_eq, Real.dist_eq] using dist_le_pi_dist s t 0
  let X (s : D) : Ω → ℝ := hW.cylindricalIntegration (F (g s))
  let V' (s : D) (ω : Ω) := V (g s, ω)
  have hX (s : D) : StronglyMeasurable (X s) := Lp.stronglyMeasurable _
  have hMom (s t : D) : eLpNorm (fun ω => X s ω - X t ω) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal ((Real.sqrt (p + 2) * (L * d)) * dist s t ^ (1 : ℝ)) := by
    refine (hW.eLpNorm_sub_cylindricalIntegration_le_sqrt_add_two (F (g s)) (F (g t)) hp).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.rpow_one, mul_assoc (Real.sqrt (p + 2)), mul_assoc L]
    exact mul_le_mul_of_nonneg_left ((hF _ _).trans (mul_le_mul_of_nonneg_left (hdist s t) hL))
      (Real.sqrt_nonneg _)
  obtain ⟨hm, hBd⟩ := eLpNorm_iSup_continuous_unitBox_sub_le X V' o hX
    (Eventually.of_forall fun ω => (hVc ω).comp hgc) (fun s => hVe (g s))
    (one_le_two.trans hp) (γ := 1) zero_le_one
    (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hL hd.le)) hMom
  have hSup (ω : Ω) : (⨆ t : Icc a b, ‖V (t.1, ω) - V (a, ω)‖ₑ) =
      ⨆ s : D, ‖V' s ω - V' o ω‖ₑ := by
    rw [← hCover.iSup_comp (fun t : Icc a b => ‖V (t.1, ω) - V (a, ω)‖ₑ)]
    simp only [chart, V', hgo]
  simp_rw [hSup]
  exact ⟨hm, by simpa only [Nat.cast_one] using hBd⟩

variable {n : ℕ} {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}

/-- The actual flat-tested band has one continuous version on the closed
terminal interval with centered time-supremum moments on each subinterval. -/
theorem exists_continuous_tested_terminal_lagLocalizedCurvature_and_iSup_sub_le
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)] (S : YMHSetting n 𝔤 E) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧
      ∀ {χ : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) χ →
        (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
      ∃ C : ℝ, 0 < C ∧
        ∀ {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤},
          IsInitialClassFlow S κ T A₀ B → κ < 1 → 0 < T → T ≤ 1 →
        ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
          IsCovHeatKernelCurv S S.bracket T B q →
        let M := gronwallPertLoss S C₀ T B 2
        M ≠ ⊤ ∧ ∀ {ρ : ℝ → ℝ}, ρ ∈ mollifierClass →
          ∀ {ε N r : ℝ} {H : ℝ≥0}, 0 < ε → 0 < N → T ≤ (H : ℝ) →
          ∀ (hr : 0 < r), r ≤ 1 → ∀ (x₀ : Torus2) (v : OneFormVal 𝔤)
            (hW : IsCylindricalWiener 𝓕 P W),
            let R (u : ℝ) := cylindricalTimeWindow H (fun z => ∫ x : Torus2,
              (lagLocalizedCovariantHeatKernel q ρ χ ε N u x z.1 z.2).adjoint
                (torusHeatSmoothingTest hr x₀ v x))
            let μ : Measure (ℝ × Torus2) := volume
            ∃ (F : Icc (0 : ℝ) T → cylindricalIntervalClosure (OneFormVal 𝔤))
              (V : Icc (0 : ℝ) T × Ω → ℝ),
              (∀ u, (F u : Lp (OneFormVal 𝔤) 2 μ) =ᵐ[μ] R u) ∧
              Measurable V ∧ (∀ ω, Continuous (fun u => V (u, ω))) ∧
              (∀ u, (fun ω => V (u, ω)) =ᵐ[P] (hW.cylindricalIntegration (F u) : Ω → ℝ)) ∧
              ∀ (a b : Icc (0 : ℝ) T), a < b → ∀ p : ℝ, 2 ≤ p →
                let U (ω : Ω) := ⨆ u : Icc a b, ‖V (u.1, ω) - V (a, ω)‖ₑ
                let L := C * M.toReal * min 1 (N * Real.sqrt r)⁻¹ * ‖v‖ * N ^ 2
                AEStronglyMeasurable U P ∧
                  eLpNorm U (ENNReal.ofReal p) P ≤
                    ENNReal.ofReal (Real.sqrt (p + 2) * (L * ((b : ℝ) - (a : ℝ)))) *
                      (2 : ℝ≥0∞) ^ (1 / p) * (1 - (2 : ℝ≥0∞) ^ (1 / p - 1))⁻¹ := by
  filter_upwards [exists_norm_sub_and_eLpNorm_sub_tested_terminal_lagLocalizedCurvature_le_Icc
    (P := P) (W := W) S] with C₀ h
  obtain ⟨hC₀, h⟩ := h
  refine ⟨hC₀, ?_⟩
  intro χ hχ hχ01 hχs
  obtain ⟨C, hC, h⟩ := h hχ hχ01 hχs
  refine ⟨C, hC, ?_⟩
  intro κ T A₀ B hI hκ hT₀ hT₁ q hq M
  obtain ⟨hM, h⟩ := h hI hκ hT₀ hT₁ hq
  refine ⟨hM, ?_⟩
  intro ρ hρ ε N r H hε hN hH hr hr₁ x₀ v hW R μ
  obtain ⟨F, hF, hInc⟩ := h hρ hε hN hH hr hr₁ x₀ v hW
  let A := C * M.toReal * min 1 (N * Real.sqrt r)⁻¹ * ‖v‖
  have hA : 0 ≤ A := by
    have hσ : 0 ≤ min 1 (N * Real.sqrt r)⁻¹ :=
      le_min zero_le_one (inv_nonneg.2 (mul_nonneg hN.le (Real.sqrt_nonneg r)))
    dsimp only [A]
    positivity
  let G (u : Icc (0 : ℝ) T) := F u
  have hG (s t : Icc (0 : ℝ) T) :
      ‖G s - G t‖ ≤ (A * N ^ 2) * |(s : ℝ) - (t : ℝ)| := by
    refine (hInc t t.2 s s.2).1.trans ?_
    change A * min 1 (N ^ 2 * |(s : ℝ) - (t : ℝ)|) ≤ (A * N ^ 2) * |(s : ℝ) - (t : ℝ)|
    rw [mul_assoc A (N ^ 2)]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) hA
  obtain ⟨V, hV, hVc, hVe, hSup⟩ :=
    hW.exists_continuous_modification_and_eLpNorm_iSup_Icc_sub_le hT₀.le G
      (mul_nonneg hA (sq_nonneg N)) hG
  exact ⟨G, V, fun u => hF u u.2, hV, hVc, hVe, hSup⟩

/-- At a fixed terminal time, the spatial tests of one lag-band version agree
with all cylindrical representatives on a common noise horizon. -/
theorem IsInitialClassFlow.exists_tested_lagBandCurvatureFamily_fixedHorizon_sameWiener
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
    {S : YMHSetting n 𝔤 E} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1) {b H : ℝ≥0} (hbT : (b : ℝ) ≤ T) (hbH : b ≤ H)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {N : ℝ} (hN : 0 < N) (hW : IsCylindricalWiener 𝓕 P W) :
    ∃ (F : Torus2 → Fin (Module.finrank ℝ (OneFormVal 𝔤)) →
        cylindricalIntervalClosure (OneFormVal 𝔤)) (X : Torus2 × Ω → OneFormVal 𝔤),
      Measurable X ∧
      (∀ x, (fun ω => X (x, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (F x)) ∧
      (∀ x j, (F x j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (lagLocalizedCovariantHeatKernel q ρ χ ε N b x) j 0 b) ∧
      ∀ (φ : C(Torus2, OneFormVal 𝔤)) (G : cylindricalIntervalClosure (OneFormVal 𝔤)),
        (G : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalTimeWindow H (fun z => ∫ x : Torus2,
            (lagLocalizedCovariantHeatKernel q ρ χ ε N b x z.1 z.2).adjoint (φ x)) →
        (fun ω => ∫ x, inner ℝ (φ x) (X (x, ω))) =ᵐ[P] (hW.cylindricalIntegration G : Ω → ℝ) := by
  obtain ⟨F, X, hX, hVersion, hF, hTests⟩ :=
    hI.exists_tested_lagBandCurvatureFamily_sameWiener hκ hT hbT hq hρ hχsmooth hχ hSupp ε hN hW
  refine ⟨F, X, hX, hVersion, hF, fun φ G hG => ?_⟩
  obtain ⟨G', _, hTest, hG', _⟩ := hTests φ
  let R (z : ℝ × Torus2) := ∫ x : Torus2,
    (lagLocalizedCovariantHeatKernel q ρ χ ε N b x z.1 z.2).adjoint (φ x)
  have hWindow : cylindricalTimeWindow H R = cylindricalTimeWindow b R := by
    funext z
    by_cases hz : z.1 ∈ Ioc (0 : ℝ) b
    · have h := Ioc_subset_Ioc_right (NNReal.coe_le_coe.2 hbH) hz
      exact (indicator_of_mem (show z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) H from h) R).trans
        (indicator_of_mem (show z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) b from hz) R).symm
    · have hZero (hzH : z.1 ∈ Ioc (0 : ℝ) H) : R z = 0 := by
        have hzb : (b : ℝ) ≤ z.1 := le_of_not_ge fun h => hz ⟨hzH.1, h⟩
        have hOut : N ^ 2 * ((b : ℝ) - z.1) ∉ Icc (1 / 16 : ℝ) 16 := by
          intro h
          have h' := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg N) (sub_nonpos.2 hzb)
          linarith only [h.1, h']
        simp only [R, lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem q hSupp ρ ε N b _ _ _ hOut,
          map_zero, zero_apply, integral_zero]
      change (Prod.fst ⁻¹' Ioc (0 : ℝ) H).indicator R z =
        (Prod.fst ⁻¹' Ioc (0 : ℝ) b).indicator R z
      rw [indicator_of_notMem (show z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) b from hz)]
      exact indicator_apply_eq_zero.mpr fun hzH => hZero hzH
  have hG'₀ : (G' : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalTimeWindow b R := hG'
  rw [← hWindow] at hG'₀
  have hEq : G = G' := Subtype.ext (Lp.ext (hG.trans hG'₀.symm))
  simpa only [hEq] using hTest

end YangMillsGlobal

end
