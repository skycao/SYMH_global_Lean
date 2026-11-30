/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.NearYMWholeSlabCurvatureJets
public import YangMillsGlobal.Stochastic.NearYMWholeSlabComposition
public import YangMillsGlobal.Frozen.Section11.CurvatureL2
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Params.DeltaLossOf

import YangMillsGlobal.Stochastic.NearYMWholeSlabWindow
import YangMillsGlobal.Stochastic.NearYMWholeSlabSemisimple
import YangMillsGlobal.Stochastic.NearYMWholeSlabComparison
import YangMillsGlobal.Stochastic.NearYMWholeSlabScalar
import YangMillsGlobal.Stochastic.NearYMDecayLogarithmicBound
import YangMillsGlobal.Stochastic.NearYMDecayExpectation
import YangMillsGlobal.Stochastic.NearYMDecayTraceIntegral
import YangMillsGlobal.Stochastic.NearYMDecay
import YangMillsGlobal.Stochastic.RefinedFluctuations
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.Stochastic.SlabFieldChaos
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel
import YangMillsGlobal.Deterministic.HiggsEvolution
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Whole-slab decay near Yang–Mills connections -/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace YangMillsGlobal

universe u

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Kern" => ℝ → Torus2 → ℝ → Torus2 → Conn →L[ℝ] Conn

/-- Internal (#98; TeX L2205–2224). Whole first-half noise window, with the
same-noise pointwise identification for the propagated midpoint field. -/
@[expose] def wholeSlabDecayJob (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∀ C₁ C₂ : ℝ, 0 < C₁ → 0 < C₂ → ∃ b η T₀ : ℝ, 0 < b ∧ 0 < η ∧ 0 < T₀ ∧
      ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual Conn)
        (hW : IsCylindricalWiener 𝓕 P W),
        ∀ (T : ℝ), T ∈ Ioo 0 T₀ → ∀ (B : ℝ → Torus2 → Conn) (q : Kern),
          IsYMFlowOn S (Icc 0 T) B → IsCovHeatKernelCurv S S.bracket T B q →
          lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
          nearYMWholeSlab_dissipation S B 0 T ≤ C₁ / Real.sqrt T →
          C₂ * |Real.log T| / T ≤ curvatureL2 S (B T) →
          ∃ Z : Torus2 × Ω → Conn, StronglyMeasurable Z ∧
            MemLp Z 2 ((volume : Measure Torus2).prod P) ∧
            (∀ x : Torus2, ∀ᵐ ω ∂P, Tendsto
              (fun r => noisePathIntegral (W ω) (fun s y => q s y T x) r (T / 2))
              (𝓝[>] (0 : ℝ)) (𝓝 (Z (x, ω)))) ∧
            (∀ {κ' : ℝ}, 0 < κ' → κ' ≤ 2 →
              ∀ {Ψ : Ω → TestDual Conn} {v : Ω → ℝ → Torus2 → Conn},
              NearYMWholeSlabTestedMidpoint hW q (T / 2) Ψ →
              (∀ᵐ ω ∂P, IsCovHeatPropagationCurv S S.bracket κ' (T / 2)
                (fun r => B (T / 2 + r)) (Ψ ω) (v ω)) →
              ∀ᵐ ω ∂P, ∀ x : Torus2, v ω (T / 2) x = Z (x, ω)) ∧
            let cost := fun ω =>
              ∫ x : Torus2, inner ℝ (curvature S (B T) x 0 1)
                (S.bracket (Z (x, ω) 0) (Z (x, ω) 1))
            Integrable cost P ∧ (∫ ω, cost ω ∂P) ≤ -b * |Real.log T| ^ (1 + η) / T

private theorem decay_integrable_cost (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Torus2 → 𝔤} (hX : Continuous X) {Z : Torus2 × Ω → Conn}
    (hZ : StronglyMeasurable Z) (hLp : MemLp Z 2 ((volume : Measure Torus2).prod P)) :
    Integrable (fun ω => ∫ x : Torus2, inner ℝ (X x)
      (S.bracket (Z (x, ω) 0) (Z (x, ω) 1))) P := by
  let Q (p : Torus2 × Ω) := inner ℝ (X p.1) (S.bracket (Z p 0) (Z p 1))
  let A := S.bracket.toContinuousBilinearMap
  obtain ⟨N, hN⟩ := isCompact_univ.exists_bound_of_continuousOn hX.continuousOn
  have hEval (i : Fin 2) : StronglyMeasurable (fun p : Torus2 × Ω => Z p i) :=
    (PiLp.continuous_apply 2 _ i).comp_stronglyMeasurable hZ
  have hAc : Continuous (fun p : 𝔤 × 𝔤 => A p.1 p.2) :=
    (A.continuous.comp continuous_fst).clm_apply continuous_snd
  have hBracket : StronglyMeasurable (fun p : Torus2 × Ω => S.bracket (Z p 0) (Z p 1)) :=
    hAc.comp_stronglyMeasurable ((hEval 0).prodMk (hEval 1))
  have hQ : StronglyMeasurable Q :=
    (hX.stronglyMeasurable.comp_measurable measurable_fst).inner hBracket
  have hInt : Integrable Q ((volume : Measure Torus2).prod P) := by
    refine (hLp.norm.integrable_sq.const_mul (N * ‖A‖)).mono' hQ.aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    calc
      ‖Q p‖ ≤ ‖X p.1‖ * ‖A (Z p 0) (Z p 1)‖ := norm_inner_le_norm _ _
      _ ≤ N * (‖A‖ * ‖Z p‖ * ‖Z p‖) := by
        refine mul_le_mul (hN _ (mem_univ _)) ((A.le_opNorm₂ _ _).trans ?_)
          (norm_nonneg _) ((norm_nonneg (X p.1)).trans (hN p.1 (mem_univ _)))
        gcongr <;> exact PiLp.norm_apply_le _ _
      _ = (N * ‖A‖) * ‖Z p‖ ^ 2 := by ring
  exact hInt.integral_prod_right

private theorem decay_expectation_eq_trace (S : YMHSetting n 𝔤 V)
    {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Conn}
    (hW : IsCylindricalWiener 𝓕 P W) {U : ℝ} {B : ℝ → Torus2 → Conn} {q : Kern}
    (hB : IsYMFlowOn S (Icc 0 U) B) (hU : U ≤ 1) (hq : IsCovHeatKernelCurv S S.bracket U B q)
    {σ : ℝ≥0} (hσ : 0 < σ) (hσU : (σ : ℝ) < U) {Z : Torus2 × Ω → Conn}
    (hZ : StronglyMeasurable Z)
    (hPath : ∀ x : Torus2, ∀ᵐ ω ∂P, Tendsto
      (fun r => noisePathIntegral (W ω) (fun s y => q s y U x) r σ)
      (𝓝[>] (0 : ℝ)) (𝓝 (Z (x, ω)))) :
    (∫ ω, (∫ x : Torus2, inner ℝ (curvature S (B U) x 0 1)
      (S.bracket (Z (x, ω) 0) (Z (x, ω) 1))) ∂P) =
      nearYMWholeSlab_bracketTrace S B q 0 σ U := by
  obtain ⟨Y, hY, _, hYPath, hYExpect⟩ :=
    hW.exists_terminalCurvature_expectation_of_initialWindow S hB hU hq hσ hσU
  have hEq : ∀ᵐ ω ∂P, ∀ᵐ x ∂(volume : Measure Torus2), Z (x, ω) = Y (x, ω) :=
    (Measure.ae_ae_comm (μ := (volume : Measure Torus2)) (ν := P)
      (hZ.measurableSet_eq_fun hY)).mp
        (ae_of_all _ fun x => (hPath x).mp ((hYPath x).mono fun _ hy hz =>
          tendsto_nhds_unique hz hy))
  calc
    _ = ∫ ω, (∫ x : Torus2, inner ℝ (curvature S (B U) x 0 1)
            (S.bracket (Y (x, ω) 0) (Y (x, ω) 1))) ∂P :=
      integral_congr_ae (hEq.mono fun _ he => integral_congr_ae (he.mono fun _ hz => by rw [hz]))
    _ = _ := hYExpect.trans (by
      unfold nearYMWholeSlab_bracketTrace
      have hAct (x : Torus2) (w : Conn) :
          rotBlock (S.bracket (curvature S (B U) x 0 1)) w =
            Proofs.curvatureHeatAction S.bracket (curvature S (B U) x) w :=
        (curvAct_eq_rotBlock S S.bracket (B U) x w).symm
      simp_rw [inner_bracket_eq_neg_half_inner_rotBlock, hAct, ← Finset.mul_sum,
        integral_const_mul])

private theorem decay_bracketTrace_translate (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → Conn) (q : Kern) (a b t : ℝ) :
    nearYMWholeSlab_bracketTrace S (fun r => B (a + r))
        (fun s y r x => q (a + s) y (a + r) x) 0 (b - a) (t - a) =
      nearYMWholeSlab_bracketTrace S B q a b t := by
  let e := (Homeomorph.addLeft a).prodCongr (Homeomorph.refl Torus2)
  have he : MeasurePreserving e (volume : Measure (ℝ × Torus2)) volume :=
    (measurePreserving_add_left (volume : Measure ℝ) a).prod
      (MeasurePreserving.id (volume : Measure Torus2))
  have hpre : e ⁻¹' (Prod.fst ⁻¹' Ioc a b) = Prod.fst ⁻¹' Ioc 0 (b - a) := by
    ext z
    change (a + z.1 ∈ Ioc a b) ↔ z.1 ∈ Ioc 0 (b - a)
    rw [mem_Ioc, mem_Ioc, lt_add_iff_pos_right, le_sub_iff_add_le, add_comm z.1 a]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  let f (z : ℝ × Torus2) :=
    ∑ i : Fin (Module.finrank ℝ Conn),
      let v := q z.1 z.2 t x (stdOrthonormalBasis ℝ Conn i)
      inner ℝ (curvature S (B t) x 0 1) (S.bracket (v 0) (v 1))
  have h := he.setIntegral_preimage_emb e.isClosedEmbedding.measurableEmbedding f
    (Prod.fst ⁻¹' Ioc a b)
  rw [hpre] at h
  have ht : a + (t - a) = t := by ring
  simp only [ht]
  exact h

private theorem decay_signal_integrable {a b t : ℝ} (hab : a ≤ b) {A : ℝ → Torus2 → ℝ}
    (hA : Continuous (fun p : Icc a b × Torus2 => A p.1 p.2)) :
    IntegrableOn (fun s => ∫ y, A s y ^ 2 * Real.exp (2 * A s y * (t - s))) (Ioc a b) := by
  have hc : Continuous (fun p : Icc a b × Torus2 =>
      A p.1 p.2 ^ 2 * Real.exp (2 * A p.1 p.2 * (t - p.1))) :=
    (hA.pow 2).mul (((hA.const_mul 2).mul
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).rexp)
  have hInt : ContinuousOn (fun s => ∫ y, A s y ^ 2 * Real.exp (2 * A s y * (t - s)))
      (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun s : Icc a b => ∫ y, A s y ^ 2 * Real.exp (2 * A s y * (t - s)))
    simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
      (μ := (volume : Measure Torus2)) (s := univ) hc isCompact_univ
  exact (hInt.intervalIntegrable_of_Icc hab).1

private theorem decay_signal_lower {a b t M : ℝ} (hab : a ≤ b) (hbt : b ≤ t) (hM : 0 ≤ M)
    {A : ℝ → Torus2 → ℝ} (hA : Continuous (fun p : Icc a b × Torus2 => A p.1 p.2))
    (hA₀ : ∀ s y, 0 ≤ A s y)
    (hInt : IntegrableOn (fun s => ∫ y, A s y ^ 2 * Real.exp (2 * A s y * (t - s))) (Ioc a b))
    (hMean : ∀ s ∈ Ioc a b, M ≤ (∫ y, A s y) / (volume (univ : Set Torus2)).toReal) :
    (b - a) * ((volume (univ : Set Torus2)).toReal * M ^ 2 * Real.exp (2 * (t - b) * M)) ≤
      ∫ s in Ioc a b, ∫ y, A s y ^ 2 * Real.exp (2 * A s y * (t - s)) := by
  let v := (volume (univ : Set Torus2)).toReal
  have hv : 0 < v := by
    dsimp [v]
    rw [torus_volume_univ, ENNReal.toReal_ofReal (by positivity)]
    positivity
  let c := v * M ^ 2 * Real.exp (2 * (t - b) * M)
  have hConst : (∫ _ in Ioc a b, c) = (b - a) * c := by
    rw [setIntegral_const, measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]
  change (b - a) * c ≤ _
  rw [← hConst]
  refine setIntegral_mono_on (integrableOn_const (measure_Ioc_lt_top.ne))
    hInt measurableSet_Ioc fun s hs => ?_
  have hSlice : Continuous (A s) := hA.comp
    (continuous_const (y := (⟨s, Ioc_subset_Icc_self hs⟩ : Icc a b)) |>.prodMk continuous_id)
  have ht : 0 ≤ t - s := sub_nonneg.mpr (hs.2.trans hbt)
  let μ := (∫ y, A s y) / v
  have hμ : M ≤ μ := hMean s hs
  have hJ := nearYMWholeSlab_jensen_sq_exp (A s) hSlice (hA₀ s) ht
  change (∫ y, A s y) ^ 2 / v * Real.exp (2 * (t - s) * (∫ y, A s y) / v) ≤ _ at hJ
  have hJ' : v * μ ^ 2 * Real.exp (2 * (t - s) * μ) ≤
      ∫ y, A s y ^ 2 * Real.exp (2 * A s y * (t - s)) := by
    have hSq : v * μ ^ 2 = (∫ y, A s y) ^ 2 / v := by
      dsimp only [μ]
      field_simp
    have hSwap (y : Torus2) : 2 * A s y * (t - s) = 2 * (t - s) * A s y := by ring
    rw [hSq]
    simpa only [μ, mul_div_assoc, hSwap] using hJ
  refine le_trans ?_ hJ'
  dsimp only [c]
  gcongr
  exact hs.2

private theorem decay_translated_signal_lower {a b t M : ℝ}
    (hab : a ≤ b) (hbt : b ≤ t) (hM : 0 ≤ M)
    {A : ℝ → Torus2 → ℝ} (hA : Continuous (fun p : Icc a b × Torus2 => A p.1 p.2))
    (hA₀ : ∀ s y, 0 ≤ A s y)
    (hMean : ∀ s ∈ Ioc a b, M ≤ (∫ y, A s y) / (volume (univ : Set Torus2)).toReal) :
    (b - a) * ((volume (univ : Set Torus2)).toReal * M ^ 2 * Real.exp (2 * (t - b) * M)) ≤
      ∫ s in Ioc 0 (b - a), ∫ y, A (a + s) y ^ 2 * Real.exp (2 * A (a + s) y * (t - a - s)) := by
  let signal (s : ℝ) := ∫ y, A s y ^ 2 * Real.exp (2 * A s y * (t - s))
  let shift := Homeomorph.addLeft a
  have hShiftApply (r : ℝ) : shift r = a + r := rfl
  have hShift := measurePreserving_add_left (volume : Measure ℝ) a
  have hPre : shift ⁻¹' Ioc a b = Ioc 0 (b - a) := by
    ext s
    change (a + s ∈ Ioc a b) ↔ s ∈ Ioc 0 (b - a)
    rw [mem_Ioc, mem_Ioc, lt_add_iff_pos_right, le_sub_iff_add_le, add_comm s a]
  have hShiftInt := hShift.integrableOn_comp_preimage shift.isClosedEmbedding.measurableEmbedding
    (f := signal) (s := Ioc a b)
  change IntegrableOn (signal ∘ shift) (shift ⁻¹' Ioc a b) ↔ _ at hShiftInt
  rw [hPre] at hShiftInt
  have hRelA : Continuous (fun p : Icc (0 : ℝ) (b - a) × Torus2 => A (a + p.1) p.2) := by
    let lift (p : Icc (0 : ℝ) (b - a) × Torus2) : Icc a b × Torus2 :=
      (⟨a + p.1, ⟨by linarith [p.1.property.1], by linarith [p.1.property.2]⟩⟩, p.2)
    have hLift : Continuous lift :=
      ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
        continuous_snd
    exact hA.comp hLift
  have hRelative := decay_signal_integrable (t := t - a)
    (A := fun s y => A (a + s) y) (sub_nonneg.mpr hab) hRelA
  have hAbsolute : IntegrableOn signal (Ioc a b) :=
    hShiftInt.mp (by simpa only [hShiftApply, signal, Function.comp_def, sub_sub] using hRelative)
  have he := hShift.setIntegral_preimage_emb shift.isClosedEmbedding.measurableEmbedding
    signal (Ioc a b)
  change (∫ s in shift ⁻¹' Ioc a b, signal (shift s)) = _ at he
  rw [hPre] at he
  have he' : (∫ s in Ioc 0 (b - a), ∫ y,
      A (a + s) y ^ 2 * Real.exp (2 * A (a + s) y * (t - a - s))) = ∫ s in Ioc a b, signal s := by
    simpa only [hShiftApply, signal, sub_sub] using he
  exact (decay_signal_lower hab hbt hM hA hA₀ hAbsolute hMean).trans_eq he'.symm

/-- Internal (#98). The whole-slab signed estimate and same-noise identification. -/
theorem wholeSlabDecay_internal (S : YMHSetting n 𝔤 V) : wholeSlabDecayJob S := by
  obtain ⟨cstar, hcstar, hShort⟩ := exists_nearYM_terminalCurvature_expectation_logarithmic_le S
  obtain ⟨c𝔤, hc𝔤, hAd⟩ := nearYMWholeSlab_adCurvature_lower S
  unfold wholeSlabDecayJob
  filter_upwards [nearYMWholeSlab_exists_window S, nearYMWholeSlab_bracketTrace_compare S]
    with C₀ hWindow hCompare
  filter_upwards [hWindow, hCompare, Ioo_mem_nhdsGT (zero_lt_one' ℝ)]
    with ϰ hWindow hCompare hϰ
  intro C₁ C₂ hC₁ hC₂
  obtain ⟨a₀, K, T₁, ha₀, hK, hT₁, hWindow⟩ := hWindow C₁ cstar hC₁ hcstar
  obtain ⟨C, U₁, hC, hU₁, hShort⟩ := hShort K hK.le
  obtain ⟨T₂, hT₂, hAd⟩ := hAd C₁ C₂ K hC₁ hC₂ hK
  obtain ⟨D, T₃, hD, hT₃, hCompare⟩ := hCompare C₁ hC₁
  let v := (volume (univ : Set Torus2)).toReal
  have hv : 0 < v := by
    dsimp [v]
    rw [torus_volume_univ, ENNReal.toReal_ofReal (by positivity)]
    positivity
  let A₀ := c𝔤 * C₂ / v
  have hA₀ : 0 < A₀ := div_pos (mul_pos hc𝔤 hC₂) hv
  let η := a₀ * A₀
  have hη : 0 < η := mul_pos ha₀ hA₀
  let c₁ := (1 / (4 * Real.pi)) * (v * a₀ * A₀ ^ 2 * Real.exp (-2 * η))
  let c₂ := 4 * C / a₀
  let c₃ := D / a₀
  obtain ⟨b, hb, hAsym⟩ := nearYMWholeSlab_scalar_asymptotics (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
    (by dsimp [c₁]; positivity) (by dsimp [c₂]; positivity) (by dsimp [c₃]; positivity) hη
  obtain ⟨L₀, hLarge⟩ := eventually_atTop.mp <|
    (eventually_ge_atTop (2 : ℝ)).and
      ((Real.tendsto_log_atTop.eventually_ge_atTop (2 : ℝ)).and hAsym)
  let T₀ := min T₁ (min T₂ (min T₃ (min U₁ (min 1 (Real.exp (-L₀))))))
  refine ⟨b, η, T₀, hb, hη, by dsimp [T₀]; positivity, ?_⟩
  intro Ω mΩ P hP 𝓕 W hW T hT B q hB hq hLoss hDiss hTerminal
  have hT₀ := hT.1
  have hThreshold := hT.2
  simp only [T₀, lt_min_iff] at hThreshold
  obtain ⟨hTT₁, hTT₂, hTT₃, hTU₁, hTsmall, hTlog⟩ := hThreshold
  let L := |Real.log T|
  have hlog : Real.log T = -L := by
    dsimp [L]
    rw [abs_of_neg (Real.log_neg hT₀ hTsmall), neg_neg]
  have hLL₀ : L₀ ≤ L := by
    have h := Real.log_le_log hT₀ hTlog.le
    rw [hlog, Real.log_exp] at h
    linarith
  obtain ⟨hL₂, hlogL₂, hPower⟩ := hLarge L hLL₀
  have hL : 0 < L := by linarith
  have hlogL : 0 < Real.log L := by linarith
  obtain ⟨t₀, m, t₁, hLeft, h₀m, hm₁, hGap, hRight, hLen, hDur, hHalf,
    hJet, hNear, hCurv⟩ := hWindow ⟨hT₀, hTT₁⟩ hB hLoss hDiss
  change m - t₀ = a₀ * T / L at hLen
  have ht₀ : 0 ≤ t₀ := by linarith
  have ht₁ : t₁ ≤ T := by linarith
  let U := (t₁ - t₀).toNNReal
  let σ := (m - t₀).toNNReal
  have hU : (U : ℝ) = t₁ - t₀ := Real.coe_toNNReal _ (by linarith)
  have hσ : (σ : ℝ) = m - t₀ := Real.coe_toNNReal _ (by linarith)
  have hUp : 0 < (U : ℝ) := by rw [hU]; linarith
  have hσp : 0 < σ := NNReal.coe_pos.mp (by rw [hσ]; linarith)
  have hσU : (σ : ℝ) < U := by rw [hσ, hU]; linarith
  have hUT : (U : ℝ) ≤ T := by rw [hU]; linarith
  have hκ : kappaOf ϰ ≤ 1 := by
    unfold kappaOf
    exact pow_le_one₀ hϰ.1.le hϰ.2.le
  have hU₂ : T ^ 2 ≤ (U : ℝ) := by
    rw [hU, ← Real.rpow_natCast]
    calc
      _ ≤ T ^ (1 + kappaOf ϰ) :=
        Real.rpow_le_rpow_of_exponent_ge hT₀ hTsmall.le (by push_cast; linarith only [hκ])
      _ ≤ _ := (le_sub_iff_add_le).mpr (by linarith only [hGap, h₀m])
  let H := |Real.log (U : ℝ)|
  have hHU : L ≤ H ∧ H ≤ 2 * L := by
    have h₀ := Real.log_le_log (pow_pos hT₀ 2) hU₂
    have h₁ := Real.log_le_log hUp hUT
    rw [Real.log_pow, Nat.cast_ofNat] at h₀
    dsimp only [H]
    rw [hlog] at h₀ h₁
    rw [abs_of_neg (Real.log_neg hUp (hUT.trans_lt hTsmall))]
    exact ⟨by linarith, by linarith⟩
  have hℓ₀ : 0 ≤ Real.log H := Real.log_nonneg (by linarith [hHU.1])
  have hℓ : Real.log H ≤ 2 * Real.log L := calc
    _ ≤ Real.log (2 * L) := Real.log_le_log (by linarith [hHU.1]) hHU.2
    _ = Real.log 2 + Real.log L := Real.log_mul (by norm_num) hL.ne'
    _ ≤ _ := by linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hL₂]
  have hDur' : (U : ℝ) = a₀ * T * Real.log L / L := hU.trans hDur
  have hLag : t₁ - m = a₀ * T * (Real.log L - 1) / L := by
    calc
      _ = (t₁ - t₀) - (m - t₀) := by ring
      _ = _ := by rw [hDur, hLen]; ring
  have hError : C * (Real.log H ^ 2 / U) ≤ c₂ * L * Real.log L / T := calc
    _ ≤ C * ((2 * Real.log L) ^ 2 / U) := by gcongr
    _ = _ := by rw [hDur']; dsimp [c₂]; field_simp; ring
  have hCompareError : D / (t₁ - m) = (c₃ * L / (Real.log L - 1)) / T := by
    rw [hLag]
    dsimp [c₃]
    field_simp
  -- Apply the short-window estimate at relative times and transfer its deterministic trace.
  let B₀ := fun r => B (t₀ + r)
  let q₀ : Kern := fun s y t x => q (t₀ + s) y (t₀ + t) x
  have hB₀ : IsYMFlowOn S (Icc 0 (U : ℝ)) B₀ :=
    (hB.comp_const_add t₀).mono fun r hr => show t₀ + r ∈ Icc 0 T from
      ⟨by linarith [hr.1], by linarith [hr.2, hU]⟩
  have hq₀ : IsCovHeatKernelCurv S S.bracket U B₀ q₀ :=
    IsCovHeatKernelCurv.mono_horizon S S.bracket (by rw [hU]; linarith)
      (IsCovHeatKernelCurv.comp_const_add S S.bracket ht₀ hq)
  have hNear' : (Proofs.nearYangMillsFlowNorm S U B₀).toReal ≤
      K * Real.log H ^ (100 : ℕ) / (Real.sqrt H * U) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hNear).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  obtain ⟨Y, hY, _, hYPath, hYbound⟩ := hShort hW (NNReal.coe_pos.mp hUp) (hUT.trans_lt hTU₁)
    hB₀ hq₀ hσp (by rw [hσ, hU]; exact hHalf) hNear' hCurv
  have hYtrace := decay_expectation_eq_trace S hW hB₀ (hUT.trans hTsmall.le) hq₀ hσp hσU hY hYPath
  have hYtraceAbs := hYtrace.trans (show nearYMWholeSlab_bracketTrace S B₀ q₀ 0 σ U =
    nearYMWholeSlab_bracketTrace S B q t₀ m t₁ by
      rw [hσ, hU]
      exact decay_bracketTrace_translate S B q t₀ m t₁)
  rw [hYtraceAbs] at hYbound
  let A (s : ℝ) (y : Torus2) := ‖(S.bracket (curvature S (B s) y 0 1)).toContinuousLinearMap‖
  have hF := continuous_curvature_on_torus_slab S hT₀ (hB.1.of_le (by simp))
  have hF₀ : Continuous (fun p : Icc (0 : ℝ) T × Torus2 => curvature S (B p.1) p.2 0 1) :=
    (continuous_apply 1).comp ((continuous_apply 0).comp hF)
  have hSub : Continuous (fun p : Icc t₀ m × Torus2 =>
      ((⟨(p.1 : ℝ), ⟨ht₀.trans p.1.property.1, by linarith [p.1.property.2]⟩⟩ : Icc 0 T), p.2)) :=
    ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd
  have hA : Continuous (fun p : Icc t₀ m × Torus2 => A p.1 p.2) :=
    (S.bracket.toContinuousBilinearMap.continuous.comp (hF₀.comp hSub)).norm
  have hAd' := hAd ⟨hT₀, hTT₂⟩ hB hDiss hTerminal
  have hMoment (s : ℝ) (hs : s ∈ Ioc t₀ m) :
      A₀ * L / T ≤ (∫ y, A s y) / v := by
    have h := (hAd' s ⟨hLeft.trans hs.1.le, by linarith [hs.2]⟩).2
      (hJet s ⟨hs.1.le, hs.2.trans hm₁.le⟩)
    calc
      _ = (c𝔤 * C₂ * L / T) / v := by dsimp [A₀]; ring
      _ ≤ _ := (div_le_div_iff_of_pos_right hv).mpr h
  have hSignal := decay_translated_signal_lower h₀m.le hm₁.le
    (show 0 ≤ A₀ * L / T by positivity) hA (fun _ _ => norm_nonneg _) hMoment
  have hSignalScale : v * a₀ * A₀ ^ 2 * Real.exp (-2 * η) * L ^ (1 + 2 * η) / T =
      (m - t₀) * (v * (A₀ * L / T) ^ 2 * Real.exp (2 * (t₁ - m) * (A₀ * L / T))) := by
    have hExp : 2 * (t₁ - m) * (A₀ * L / T) = Real.log L * (2 * η) + (-2 * η) := by
      rw [hLag]
      dsimp [η]
      field_simp
      ring
    rw [hExp, Real.exp_add, ← Real.rpow_def_of_pos hL, Real.rpow_add hL, Real.rpow_one, hLen]
    field_simp
  have hSignalRelative := hSignalScale.le.trans hSignal
  rw [← hσ, ← hU] at hSignalRelative
  have hCompare' := hCompare hW ⟨hT₀, hTT₃⟩ hB hq hLoss hDiss hLeft h₀m hm₁ hGap hRight
  have hTrace : nearYMWholeSlab_bracketTrace S B q 0 (T / 2) T ≤ -b * L ^ (1 + η) / T := by
    have hShortBound : nearYMWholeSlab_bracketTrace S B q t₀ m t₁ ≤
        -(c₁ * L ^ (1 + 2 * η) / T) + c₂ * L * Real.log L / T := by
      refine hYbound.trans ?_
      have hSignalBound := mul_le_mul_of_nonpos_left hSignalRelative
        (neg_nonpos.mpr (show 0 ≤ 1 / (4 * Real.pi) by positivity))
      have hScale : -(1 / (4 * Real.pi)) *
          (v * a₀ * A₀ ^ 2 * Real.exp (-2 * η) * L ^ (1 + 2 * η) / T) =
          -(c₁ * L ^ (1 + 2 * η) / T) := by dsimp [c₁]; ring
      rw [hScale] at hSignalBound
      exact add_le_add hSignalBound hError
    rw [hCompareError] at hCompare'
    have hNeg : -(c₁ * L ^ (1 + 2 * η) / T) + c₂ * L * Real.log L / T +
        (c₃ * L / (Real.log L - 1)) / T ≤ -b * L ^ (1 + η) / T := by
      convert (div_le_div_iff_of_pos_right hT₀).mpr (neg_le_neg hPower) using 1 <;> ring
    linarith only [hCompare', hShortBound, hNeg]
  let mid := (T / 2).toNNReal
  have hmid : (mid : ℝ) = T / 2 := Real.coe_toNNReal _ (by positivity)
  have hmidp : 0 < mid := NNReal.coe_pos.mp (by rw [hmid]; positivity)
  have hmidT : (mid : ℝ) < T := by rw [hmid]; linarith
  have hProp (κ' : ℝ) (hκ' : 0 < κ') (hκ'₂ : κ' ≤ 2) :=
    nearYMWholeSlab_midpointPropagation_eq S hW hκ' hκ'₂ hmidp hmidT le_rfl hTsmall.le hB hq
  -- Continuous versions for different propagation indices agree on one common event.
  obtain ⟨Z, hZ, hZLp, hZc, hZPath, _⟩ := hProp 1 zero_lt_one (by norm_num)
  refine ⟨Z, hZ, hZLp, ?_, ?_, ?_⟩
  · simpa only [hmid] using hZPath
  · intro κ' hκ' hκ'₂ Ψ v' hΨ hv'
    obtain ⟨Z', _, _, hZ'c, hZ'Path, hIdentify⟩ := hProp κ' hκ' hκ'₂
    have hLagMid : T - (mid : ℝ) = T / 2 := by rw [hmid]; ring
    have hLagHalf : T - T / 2 = T / 2 := by ring
    have hEq := hIdentify (Ψ := Ψ) (v := v') (by simpa only [hmid] using hΨ)
      (by simpa only [hmid, hLagHalf] using hv')
    have hAll : ∀ᵐ ω ∂P, ∀ x : Torus2, Z' (x, ω) = Z (x, ω) := by
      obtain ⟨D, hD, hDense⟩ := TopologicalSpace.exists_countable_dense Torus2
      have : Countable D := hD.to_subtype
      have hOn (x : D) : ∀ᵐ ω ∂P, Z' (x, ω) = Z (x, ω) :=
        (hZ'Path x).mp ((hZPath x).mono fun _ hz hz' => tendsto_nhds_unique hz' hz)
      filter_upwards [ae_all_iff.2 hOn] with ω hOn
      exact congrFun (Continuous.ext_on hDense (hZ'c ω) (hZc ω) fun x hx => hOn ⟨x, hx⟩)
    filter_upwards [hEq, hAll] with ω hEq hAll x
    exact (by simpa only [hLagMid] using hEq x : v' ω (T / 2) x = Z' (x, ω)).trans (hAll x)
  · intro cost
    have hFc : Continuous (fun x : Torus2 => curvature S (B T) x 0 1) :=
      hF₀.comp (continuous_const (y := (⟨T, hT₀.le, le_rfl⟩ : Icc 0 T)) |>.prodMk continuous_id)
    refine ⟨decay_integrable_cost S hFc hZ hZLp, ?_⟩
    have hZtrace := decay_expectation_eq_trace S hW hB hTsmall.le hq hmidp hmidT hZ hZPath
    rw [hmid] at hZtrace
    exact hZtrace.le.trans hTrace

end YangMillsGlobal

end
