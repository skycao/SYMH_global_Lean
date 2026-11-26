module

public import YangMillsGlobal.Stochastic.CutoffDerivativeLastContractionRows

import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.Stochastic.CutoffLinearMultiplier
import YangMillsGlobal.Stochastic.CutoffLinearModSolNorm
import YangMillsGlobal.Stochastic.CutoffParaMeanDefectRate
import YangMillsGlobal.Stochastic.CutoffVarianceDefect
import YangMillsGlobal.Stochastic.CylindricalKernelChaining

/-! # Control of the subtracted derivative-outside term -/

public section

open ENNReal Filter MeasureTheory Set
open ENNReal (ofReal)
open scoped ENNReal NNReal TensorProduct Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

universe u

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ} {Ω : Type u} [MeasurableSpace Ω]

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₂" => Y ⊗[ℝ] Y

private theorem last_comp_mixed_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) {T q : ℝ}
    {f : ℝ → Torus2 → E} (hf : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Icc 0 T)).prod (volume : Measure Torus2))) :
    eLpNorm (fun t => eLpNorm (fun x => A (f t x)) ⊤ volume) (ofReal q)
        (volume.restrict (Icc 0 T)) ≤
      ‖A‖ₑ * eLpNorm (fun t => eLpNorm (f t) ⊤ volume) (ofReal q)
        (volume.restrict (Icc 0 T)) := by
  have hAf : AEStronglyMeasurable (fun z : ℝ × Torus2 => A (f z.1 z.2))
      ((volume.restrict (Icc 0 T)).prod (volume : Measure Torus2)) :=
    A.continuous.comp_aestronglyMeasurable hf
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _
    (para_spatialNorm_aesm (f := fun t x => A (f t x)) hAf) ?_
  filter_upwards [hf.prodMk_left] with t ht
  simp only [enorm_eq_self]
  rw [← ofReal_norm]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (A.continuous.comp_aestronglyMeasurable ht)
    (Eventually.of_forall fun x => A.le_opNorm (f t x)) _

private theorem last_eLpNorm_tsum_le {P : Measure Ω} {U : ℕ → Ω → ℝ≥0∞}
    (hU : ∀ m, AEMeasurable (U m) P) {p : ℝ} (hp : 1 ≤ p) {B : ℕ → ℝ≥0∞}
    (hB : ∀ m, eLpNorm (U m) (ofReal p) P ≤ B m) :
    eLpNorm (fun ω => ∑' m, U m ω) (ofReal p) P ≤ ∑' m, B m := by
  let V m := (hU m).mk (U m)
  have hV m : U m =ᵐ[P] V m := (hU m).ae_eq_mk
  rw [eLpNorm_congr_ae (show (fun ω => ∑' m, U m ω) =ᵐ[P] (fun ω => ∑' m, V m ω) from by
    filter_upwards [ae_all_iff.2 hV] with ω hω
    exact tsum_congr hω)]
  have h := eLpNorm_tsum_weighted_iSup_ennreal_le (ι := fun _ => Unit)
    (D := fun m _ => V m) (fun m _ => (hU m).measurable_mk) hp
    (fun _ => 1) B (fun _ => one_ne_top)
    (fun m _ => (eLpNorm_congr_ae (hV m).symm).le.trans (hB m))
  simpa only [iSup_unique, one_mul, Fintype.card_unit, Nat.cast_one, ENNReal.one_rpow] using h

private theorem last_ae_tsum_lt_top {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → Ω → ℝ≥0∞} (hU : ∀ m, AEMeasurable (U m) P) {B : ℕ → ℝ≥0∞}
    (hB : (∑' m, B m) < ⊤) (h : ∀ m, eLpNorm (U m) (ofReal 2) P ≤ B m) :
    ∀ᵐ ω ∂P, (∑' m, U m ω) < ⊤ := by
  have hSum : AEMeasurable (fun ω => ∑' m, U m ω) P := AEMeasurable.tsum hU
  apply ae_lt_top' hSum
  have h₁ := eLpNorm_le_eLpNorm_of_exponent_le (μ := P) (f := fun ω => ∑' m, U m ω)
    (by norm_num : (1 : ℝ≥0∞) ≤ ofReal 2)
  rw [eLpNorm_one_eq_lintegral_enorm hSum.aestronglyMeasurable] at h₁
  simp only [enorm_eq_self] at h₁
  exact (h₁.trans_lt ((last_eLpNorm_tsum_le hU (by norm_num) h).trans_lt hB)).ne

private theorem last_tendsto_pair_of_tsum {F : Type*} [AddCommGroup F]
    (N : F → ℝ≥0∞) (hZero : N 0 = 0) (hNeg : ∀ x, N (-x) = N x)
    (hAdd : ∀ x y, N (x + y) ≤ N x + N y) {X : ℕ → F}
    (h : (∑' m, N (X m - X (m + 1))) ≠ ⊤) :
    Tendsto (fun mm : ℕ × ℕ => N (X mm.1 - X mm.2)) atTop (𝓝 0) := by
  let : PseudoEMetricSpace F :=
    { edist := fun x y => N (x - y)
      edist_self := fun x => by rw [sub_self, hZero]
      edist_comm := fun x y => by rw [← neg_sub y x, hNeg]
      edist_triangle := fun x y z => by
        simpa only [sub_add_sub_cancel] using hAdd (x - y) (y - z) }
  have hc : CauchySeq X := cauchySeq_of_edist_le_of_tsum_ne_top _ (fun _ => le_rfl) h
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨j, hj⟩ := EMetric.cauchySeq_iff.1 hc ε hε
  exact (eventually_ge_atTop (j, j)).mono fun mm hm => (hj _ hm.1 _ hm.2).le

private theorem last_cutoff_rate_pow (m : ℕ) (b : ℝ) :
    ofReal ((((2 : ℝ) ^ m)⁻¹) ^ b) = (ofReal (((2 : ℝ)⁻¹) ^ b)) ^ m := by
  rw [← inv_pow, ← Real.rpow_natCast_mul (by positivity), mul_comm,
    Real.rpow_mul_natCast (by positivity), ENNReal.ofReal_pow (by positivity)]

private noncomputable abbrev last_mixedNorm {E : Type*} [NormedAddCommGroup E]
    (T q : ℝ) (f : ℝ → Torus2 → E) : ℝ≥0∞ :=
  eLpNorm (fun t => eLpNorm (f t) ⊤ volume) (ofReal q) (volume.restrict (Icc 0 T))

private theorem last_coefficient_bounds {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) {T q γ D : ℝ}
    (hq : 1 ≤ q) (hD : 0 ≤ D) {R : ℕ → ℝ → Torus2 → E} {f : ℝ → Torus2 → E}
    (hR : ∀ m, AEStronglyMeasurable (Function.uncurry (R m))
      ((volume.restrict (Icc 0 T)).prod (volume : Measure Torus2)))
    (hf : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Icc 0 T)).prod (volume : Measure Torus2)))
    (hRm : (⨆ m, last_mixedNorm T q (R m)) ≤ ofReal D)
    (hRate : ∀ m, last_mixedNorm T q (R m - f) ≤ ofReal (D * (((2 : ℝ) ^ m)⁻¹) ^ γ)) :
    let G (m : ℕ) (t : ℝ) (x : Torus2) := A (R m t x)
    let H (t : ℝ) (x : Torus2) := A (f t x)
    let B := ofReal (‖A‖ * D)
    (∀ m, last_mixedNorm T q (G m) ≤ B) ∧
      (∀ m, last_mixedNorm T q (G m - H) ≤ B * (ofReal (((2 : ℝ)⁻¹) ^ γ)) ^ m) ∧
      last_mixedNorm T q H ≤ 2 * B := by
  intro G H B
  let M := last_mixedNorm (E := F) T q
  have hGm m : AEStronglyMeasurable (Function.uncurry (G m))
      ((volume.restrict (Icc 0 T)).prod (volume : Measure Torus2)) :=
    A.continuous.comp_aestronglyMeasurable (hR m)
  have hHm : AEStronglyMeasurable (Function.uncurry H)
      ((volume.restrict (Icc 0 T)).prod (volume : Measure Torus2)) :=
    A.continuous.comp_aestronglyMeasurable hf
  have hG m : M (G m) ≤ B := by
    change last_mixedNorm T q _ ≤ ofReal (‖A‖ * D)
    rw [ENNReal.ofReal_mul (norm_nonneg A), ofReal_norm]
    refine (last_comp_mixed_le A (hR m)).trans ?_
    exact mul_le_mul_of_nonneg_left ((le_iSup (last_mixedNorm T q ∘ R) m).trans hRm) bot_le
  have hE m : M (G m - H) ≤ B * (ofReal (((2 : ℝ)⁻¹) ^ γ)) ^ m := by
    have he : G m - H = fun t x => A ((R m - f) t x) := by
      funext t x
      exact (map_sub A _ _).symm
    rw [he, ← last_cutoff_rate_pow]
    refine (last_comp_mixed_le (f := R m - f) A ((hR m).sub hf)).trans ?_
    change ‖A‖ₑ * last_mixedNorm T q (R m - f) ≤
      ofReal (‖A‖ * D) * ofReal ((((2 : ℝ) ^ m)⁻¹) ^ γ)
    rw [← ofReal_norm, ENNReal.ofReal_mul (norm_nonneg A), mul_assoc, ← ENNReal.ofReal_mul hD]
    exact mul_le_mul_of_nonneg_left (hRate m) bot_le
  refine ⟨hG, hE, ?_⟩
  have he : H = G 0 + -(G 0 - H) := by simp
  have hMneg (g : ℝ → Torus2 → F) : M (-g) = M g := by
    simp only [M, last_mixedNorm, Pi.neg_apply, eLpNorm_neg]
  have hAdd : M (G 0 + -(G 0 - H)) ≤ M (G 0) + M (-(G 0 - H)) :=
    para_mixed_add_le (g := -(G 0 - H)) hq (hGm 0) ((hGm 0).sub hHm).neg
  change M H ≤ 2 * B
  calc
    M H = M (G 0 + -(G 0 - H)) := congrArg M he
    _ ≤ M (G 0) + M (-(G 0 - H)) := hAdd
    _ ≤ 2 * B := by
      rw [hMneg, two_mul]
      exact add_le_add (hG 0) (by simpa using hE 0)

private theorem last_control_of_comparison {F : Type*} [AddCommGroup F]
    {P : Measure Ω} [IsProbabilityMeasure P] (N : F → ℝ≥0∞)
    (hZero : N 0 = 0) (hNeg : ∀ x, N (-x) = N x)
    (hAdd : ∀ x y, N (x + y) ≤ N x + N y)
    {W V E : Ω → ℕ → F} {C : ℝ}
    (hSplit : ∀ ω m, W ω m = V ω m + E ω m)
    (hW : ∀ m, AEMeasurable (fun ω => N (W ω m)) P)
    (hE : ∀ m, AEMeasurable (fun ω => N (E ω m)) P)
    (hMom : ∀ p : ℝ, 2 ≤ p →
      eLpNorm (fun ω => ⨆ m, N (V ω m)) (ofReal p) P +
        eLpNorm (fun ω => ∑' m, N (E ω m)) (ofReal p) P ≤ ofReal (C * p ^ (1 / 2 : ℝ)))
    (hD : ∀ᵐ ω ∂P, (∑' m, N (V ω m - V ω (m + 1))) < ⊤) :
    Control P W N 1 C := by
  let U (m : ℕ) (ω : Ω) := N (E ω m)
  let A (ω : Ω) := ⨆ m, N (V ω m)
  have hSup := AEMeasurable.iSup hW
  have hDom (ω : Ω) : (⨆ m, N (W ω m)) ≤ A ω + ∑' m, U m ω := by
    refine iSup_le fun m => ?_
    rw [hSplit]
    exact (hAdd _ _).trans (add_le_add (le_iSup (fun j => N (V ω j)) m)
      (le_tsum (fun j => U j ω) m))
  refine ⟨⟨hSup, fun p hp => ?_⟩, hW, ?_⟩
  · calc
      _ ≤ eLpNorm (A + fun ω => ∑' m, U m ω) (ofReal p) P :=
        eLpNorm_mono_enorm hSup.aestronglyMeasurable
          (fun ω => by simpa only [enorm_eq_self, Pi.add_apply] using hDom ω)
      _ ≤ eLpNorm A (ofReal p) P + eLpNorm (fun ω => ∑' m, U m ω) (ofReal p) P :=
        eLpNorm_add_le (ENNReal.one_le_ofReal.2 (by linarith))
      _ ≤ _ := by simpa only [Nat.cast_one] using hMom p hp
  · have hSm : AEMeasurable (fun ω => ∑' m, U m ω) P := AEMeasurable.tsum hE
    have hL := eLpNorm_le_eLpNorm_of_exponent_le (μ := P) (f := fun ω => ∑' m, U m ω)
      (by norm_num : (1 : ℝ≥0∞) ≤ ofReal 2)
    rw [eLpNorm_one_eq_lintegral_enorm hSm.aestronglyMeasurable] at hL
    simp only [enorm_eq_self] at hL
    have hS : ∀ᵐ ω ∂P, (∑' m, U m ω) < ⊤ := ae_lt_top' hSm <|
      (hL.trans_lt ((le_add_left le_rfl).trans_lt
        ((hMom 2 le_rfl).trans_lt ofReal_lt_top))).ne
    filter_upwards [hD, hS] with ω hDω hSω
    have hV := last_tendsto_pair_of_tsum N hZero hNeg hAdd (X := V ω) hDω.ne
    have hU := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hSω.ne
    have hFst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := tendsto_atTop.2 fun j =>
      (eventually_ge_atTop (j, j)).mono fun _ hm => hm.1
    have hSnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := tendsto_atTop.2 fun j =>
      (eventually_ge_atTop (j, j)).mono fun _ hm => hm.2
    have hBound := hV.add ((hU.comp hFst).add (hU.comp hSnd))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hBound) (fun _ => zero_le)
    intro mm
    change N (W ω mm.1 - W ω mm.2) ≤
      N (V ω mm.1 - V ω mm.2) + (U mm.1 ω + U mm.2 ω)
    rw [hSplit ω mm.1, hSplit ω mm.2, add_sub_add_comm, sub_eq_add_neg (E ω mm.1)]
    have hPair := hAdd (E ω mm.1) (-E ω mm.2)
    rw [hNeg] at hPair
    exact (hAdd _ _).trans (add_le_add le_rfl hPair)

private theorem last_admissible_mono (I : Inputs S χ Ω) {C₀ ϰ T₀ T₁ : ℝ}
    (hI : I.Admissible C₀ ϰ T₀) (h : T₀ ≤ T₁) : I.Admissible C₀ ϰ T₁ :=
  ⟨hI.1, hI.2.1, ⟨hI.2.2.1.1, hI.2.2.1.2.trans h⟩, hI.2.2.2⟩

private theorem last_principal_time_scaling {T ϰ C D p : ℝ} {J : ℝ≥0∞}
    (hT : 0 < T) (hT₁ : T ≤ 1) (hϰ : 0 ≤ ϰ) (hϰ₁ : ϰ ≤ 1 / 2)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hp : 0 ≤ p) (hJ : J ≠ ⊤) :
    ofReal (C * T ^ (-deltaLossOf ϰ) * Real.sqrt p) *
        ofReal (D * T ^ (-3 * deltaLossOf ϰ)) * (2 + J) ≤
      ofReal (rawScale T ϰ (C * D * (2 + J.toReal) + 1) 3 * p ^ (1 / 2 : ℝ)) := by
  have hc : ϰ ^ (254 : ℕ) ≤ (1 / 4 : ℝ) := by
    calc
      ϰ ^ (254 : ℕ) ≤ ϰ ^ (2 : ℕ) :=
        pow_le_pow_of_le_one hϰ (hϰ₁.trans (by norm_num)) (by decide)
      _ ≤ _ := by nlinarith
  have hδ : 4 * deltaLossOf ϰ ≤ 3 * lambda1Of ϰ / 2 := by
    have hd := mul_le_mul_of_nonneg_left hc (sq_nonneg ϰ)
    unfold deltaLossOf lambda1Of
    rw [show (256 : ℕ) = 2 + 254 by decide, pow_add]
    nlinarith [sq_nonneg ϰ]
  have hPow := Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by linarith :
    -(3 * lambda1Of ϰ / 2) ≤ -4 * deltaLossOf ϰ)
  have hJ' : (2 + J) = ofReal (2 + J.toReal) := by
    rw [ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 2) ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hJ, ofReal_ofNat]
  rw [hJ', ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    Real.sqrt_eq_rpow]
  apply ENNReal.ofReal_le_ofReal
  let K := C * D * (2 + J.toReal)
  change _ ≤ (K + 1) * T ^ (-(((3 : ℕ) : ℝ) * lambda1Of ϰ / 2)) * p ^ (1 / 2 : ℝ)
  simp only [Nat.cast_ofNat]
  calc
    _ = K * T ^ (-4 * deltaLossOf ϰ) * p ^ (1 / 2 : ℝ) := by
      rw [show -4 * deltaLossOf ϰ = -deltaLossOf ϰ + -3 * deltaLossOf ϰ by ring,
        Real.rpow_add hT]
      dsimp only [K]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul (le_add_of_nonneg_right zero_le_one) hPow (by positivity) (by positivity))
      (Real.rpow_nonneg hp _)

private theorem last_pair_aemeasurable (I : Inputs S χ Ω) {C₀ ϰ T₀ q a : ℝ}
    (hC₀ : 2 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀) (hχ : χ ∈ dyadicCutoffClass)
    (hT₀ : T₀ ≤ 1 / 128) (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (hq : 1 ≤ q) (ha : -1 < a) (ha₀ : a < 0)
    (hr : 1 ≤ ofReal (rOf ϰ)) (g g' : ℝ → Torus2 → Y →L[ℝ] Y₂) :
    let η := (volume : Measure ℝ).restrict (Icc 0 I.T)
    let μ := η.prod (volume : Measure Torus2)
    let M (f : ℝ → Torus2 → Y →L[ℝ] Y₂) :=
      eLpNorm (fun t => eLpNorm (f t) ⊤ volume) (ofReal q) η
    AEStronglyMeasurable (Function.uncurry g) μ → M g < ⊤ →
      AEStronglyMeasurable (Function.uncurry g') μ → M g' < ⊤ → ∀ i j : ℕ,
        AEMeasurable (fun ω => timeNorm I ϰ a
          (fun t x => g t x (I.L ω i t x) - g' t x (I.L ω j t x))) I.P := by
  intro η μ M hg hgt hg' hg't i j
  apply cutoffLinearMultiplier_timeRegLrENorm_sub_aemeasurable I hC₀ hχ hT₀
    hκ hκ₁ hI hq ha ha₀ hr ofReal_ne_top g g' _ i j
  intro U hU
  rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using hU : U = g ∨ U = g') with h | h
  · rw [h]
    exact ⟨hg, hgt⟩
  · rw [h]
    exact ⟨hg', hg't⟩

/-- Internal. The subtracted derivative-outside contribution has first-chaos
supremum moments and is almost surely Cauchy in the negative temporal norm. -/
theorem cutoffLastPrincipal_control (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    UniformBound S χ (fun I ϰ C =>
      ∀ k l : Fin 2, Control I.P (cutoffLastPrincipal I ϰ Q k l)
        (timeNorm I ϰ (-thetaOf ϰ)) 1 (rawScale I.T ϰ C 3)) := by
  have hMultiplier := cutoffLinearMultiplier_bounds S hχ Y₂
  have hMean := cutoffParaMeanDefect_rate S hχ
  unfold UniformBound at hMultiplier hMean ⊢
  filter_upwards [hMultiplier, hMean, eventually_ge_atTop (2 * ‖S.bracket.toContinuousBilinearMap‖)]
    with C₀ hMultiplier hMean hC₀
  filter_upwards [hMultiplier, hMean, eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with ϰ hMultiplier hMean hϰ hϰ₁
  obtain ⟨T₁, hT₁, C₁, hC₁, hMultiplier⟩ := hMultiplier
  obtain ⟨T₂, hT₂, C₂, hC₂, hMean⟩ := hMean
  have hϰ₀ : 0 < ϰ := hϰ
  have hϰ' : ϰ ≤ 1 := hϰ₁.le.trans (by norm_num)
  have hκ : 0 < kappaOf ϰ := by unfold kappaOf; positivity
  have hκ₁ : kappaOf ϰ < 1 := by
    unfold kappaOf
    exact pow_lt_one₀ hϰ₀.le (by linarith) (by decide)
  have hθ : 0 < thetaOf ϰ := by unfold thetaOf; positivity
  have hθ₁ : thetaOf ϰ < 1 := by
    unfold thetaOf
    exact pow_lt_one₀ hϰ₀.le (by linarith) (by decide)
  let : NormedAddCommGroup (Y →L[ℝ] Y₂) := inferInstance
  let : NormedSpace ℝ (Y →L[ℝ] Y₂) := inferInstance
  let A := cutoffLastCoefficient Q
  let γ := kappaOf ϰ / 8
  let ζ := ofReal (((2 : ℝ)⁻¹) ^ γ)
  have hζ : ζ < 1 := ofReal_lt_one.2 (Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity))
  let J := (1 - ζ)⁻¹
  have hJ : J < ⊤ := ENNReal.inv_lt_top.2 (tsub_pos_of_lt hζ)
  let C := C₁ * (‖A‖ * C₂) * (2 + J.toReal) + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨min T₁ T₂, ⟨lt_min hT₁.1 hT₂.1, (min_le_left _ _).trans hT₁.2⟩, C, hC, ?_⟩
  intro Ω _ I hI k l
  have hI₁ := last_admissible_mono I hI (min_le_left T₁ T₂)
  have hI₂ := last_admissible_mono I hI (min_le_right T₁ T₂)
  let : IsProbabilityMeasure I.P := hI.1
  let η := (volume : Measure ℝ).restrict (Icc 0 I.T)
  let μ := η.prod (volume : Measure Torus2)
  let q := 8 / kappaOf ϰ
  have hq : 1 ≤ q := (le_div_iff₀ hκ).2 (by linarith)
  let r := ofReal (rOf ϰ)
  have hr : 1 ≤ r := ENNReal.one_le_ofReal.2 (one_le_rOf hϰ₀ hϰ')
  let a := -thetaOf ϰ
  let N := timeNorm (F := Y₂) I ϰ a
  have hT : 0 < I.T := hI.2.2.1.1
  have hAdd (f g : ℝ → Torus2 → Y₂) : N (f + g) ≤ N f + N g :=
    timeRegLrENorm_add_le I.T a hr f g
  have hNeg (f : ℝ → Torus2 → Y₂) : N (-f) = N f := by
    have h := timeRegLrENorm_smul I.T a r (-1 : ℝ) f
    change timeRegLrENorm I.T a r (-f) = timeRegLrENorm I.T a r f
    simpa using h
  have hZero : N 0 = 0 := by
    change timeRegLrENorm I.T a r (0 : ℝ → Torus2 → Y₂) = 0
    simpa using timeRegLrENorm_smul I.T a r (0 : ℝ) (0 : ℝ → Torus2 → Y₂)
  let R := paraMeanDefect I ϰ k l
  obtain ⟨f, hR, hf, hRm, hRate⟩ := hMean I hI₂ k l
  let G (m : ℕ) (t : ℝ) (x : Torus2) := A (R m t x)
  let H (t : ℝ) (x : Torus2) := A (f t x)
  let E (m : ℕ) := G m - H
  let M (g : ℝ → Torus2 → Y →L[ℝ] Y₂) :=
    eLpNorm (fun t => eLpNorm (g t) ⊤ volume) (ofReal q) η
  let B := ofReal ((‖A‖ * C₂) * I.T ^ (-3 * deltaLossOf ϰ))
  have hGm (m : ℕ) : AEStronglyMeasurable (Function.uncurry (G m)) μ :=
    A.continuous.comp_aestronglyMeasurable (hR m)
  have hHm : AEStronglyMeasurable (Function.uncurry H) μ :=
    A.continuous.comp_aestronglyMeasurable hf
  have hBounds : (∀ m, M (G m) ≤ B) ∧ (∀ m, M (E m) ≤ B * ζ ^ m) ∧ M H ≤ 2 * B :=
    by simpa only [B, mul_assoc] using
      last_coefficient_bounds (R := R) (γ := γ) A hq (by positivity) hR hf hRm hRate
  obtain ⟨hG, hE, hH⟩ := hBounds
  obtain ⟨b, hb, hFixed⟩ := hMultiplier I hI₁
  have hFixed := hFixed a (by simp [a])
  have hB : B < ⊤ := ofReal_lt_top
  have hHH := hFixed H hHm (hH.trans_lt (ENNReal.mul_lt_top (by norm_num) hB))
  let X (g : ℝ → Torus2 → Y →L[ℝ] Y₂) (ω : Ω) (j : ℕ) (t : ℝ) (x : Torus2) :=
    g t x (I.L ω j t x)
  have hPair := last_pair_aemeasurable I hC₀ hχ hT₁.2 hκ hκ₁ hI₁ hq
    (neg_lt_neg hθ₁) (neg_neg_of_pos hθ) hr
  have hSingle (g : ℝ → Torus2 → Y →L[ℝ] Y₂)
      (hg : AEStronglyMeasurable (Function.uncurry g) μ) (hgt : M g < ⊤) (j : ℕ) :
      AEMeasurable (fun ω => N (X g ω j)) I.P := by
    simpa [X] using hPair g 0 hg hgt aestronglyMeasurable_const (by simp) j j
  let U (m : ℕ) (ω : Ω) := N (X (E m) ω m)
  have hEt (m : ℕ) : M (E m) < ⊤ :=
    (hE m).trans_lt (ENNReal.mul_lt_top hB (pow_lt_top (lt_trans hζ one_lt_top)))
  have hUm (m : ℕ) : AEMeasurable (U m) I.P := hSingle (E m) ((hGm m).sub hHm) (hEt m) m
  let F (p : ℝ) := ofReal (C₁ * I.T ^ (-deltaLossOf ϰ) * Real.sqrt p)
  have hU (p : ℝ) (hp : 2 ≤ p) (m : ℕ) :
      eLpNorm (U m) (ofReal p) I.P ≤ (F p * B) * ζ ^ m := by
    refine (eLpNorm_mono_enorm (hUm m).aestronglyMeasurable (g := fun ω => ⨆ j, N (X (E m) ω j))
      (fun ω => by simpa only [enorm_eq_self] using le_iSup (fun j => N (X (E m) ω j)) m)).trans ?_
    refine ((hFixed (E m) ((hGm m).sub hHm) (hEt m)).2.1 p hp).trans ?_
    change F p * M (E m) ≤ (F p * B) * ζ ^ m
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hE m) bot_le
  let W (ω : Ω) (m : ℕ) := X (G m) ω m
  have hW m : AEMeasurable (fun ω => N (W ω m)) I.P :=
    hSingle (G m) (hGm m) ((hG m).trans_lt hB) m
  have hSplit (ω : Ω) (m : ℕ) : W ω m = X H ω m + X (E m) ω m := by
    funext t x
    simp [W, X, E]
  change Control I.P W N 1 (rawScale I.T ϰ C 3)
  refine last_control_of_comparison N hZero hNeg hAdd hSplit hW hUm ?_ ?_
  · intro p hp
    calc
      _ ≤ F p * (2 * B) + ∑' m, (F p * B) * ζ ^ m :=
        add_le_add ((hHH.2.1 p hp).trans (mul_le_mul_of_nonneg_left hH bot_le))
          (last_eLpNorm_tsum_le hUm (by linarith) (hU p hp))
      _ = F p * B * (2 + J) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
        ring
      _ ≤ ofReal (rawScale I.T ϰ C 3 * p ^ ((1 : ℝ) / 2)) := by
        have hT' : I.T ≤ 1 := hI₁.2.2.1.2.trans (hT₁.2.trans (by norm_num))
        exact last_principal_time_scaling hT hT' hϰ₀.le hϰ₁.le hC₁.le (by positivity)
          (by linarith) hJ.ne
  · let D (j : ℕ) (ω : Ω) := N (X H ω j - X H ω (j + 1))
    have hDm (j : ℕ) : AEMeasurable (D j) I.P :=
      hPair H H hHm (hH.trans_lt (ENNReal.mul_lt_top (by norm_num) hB)) hHm
        (hH.trans_lt (ENNReal.mul_lt_top (by norm_num) hB)) j (j + 1)
    let τ := ofReal (((2 : ℝ)⁻¹) ^ b)
    have hτ : τ < 1 := ofReal_lt_one.2 (Real.rpow_lt_one (by norm_num) (by norm_num) hb)
    have hD (j : ℕ) :
        eLpNorm (D j) (ofReal 2) I.P ≤ (F 2 * (2 * B)) * τ ^ j := by
      have he := hHH.2.2 2 le_rfl j (j + 1)
      rw [min_eq_left (Nat.le_succ _), ENNReal.ofReal_mul (by positivity),
        last_cutoff_rate_pow] at he
      exact he.trans (by dsimp [F, τ]; rw [mul_right_comm]; gcongr)
    refine last_ae_tsum_lt_top hDm ?_ hD
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ofReal_lt_top
      (ENNReal.mul_lt_top (by norm_num) hB)) (tsum_geometric_lt_top.2 hτ)

/-- Internal. Assemble the two contributions once the commutator estimate, pointwise
integrability, and measurability of the exact cutoff norm are available. -/
theorem renorm23_control_of_commutator (I : Inputs S χ Ω) [IsProbabilityMeasure I.P]
    {ϰ A B : ℝ} (hθ : 0 < thetaOf ϰ) (hr : 1 ≤ rOf ϰ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2)
    (hTrip : ∀ᵐ ω ∂I.P, ∀ m t, t ∈ Ioc 0 I.T → ∀ x,
      Integrable (fun η => derivativeTriple I ϰ Q k l m ω η η t x) I.P)
    (hPara : ∀ m t, t ∈ Ioc 0 I.T → ∀ x,
      Integrable (fun η => (I.D ϰ η m).paracontrolled k l t x) I.P)
    (hMeas : ∀ m, AEMeasurable (fun ω => timeNorm I ϰ (-thetaOf ϰ)
      (renorm23 I ϰ Q k l ω m)) I.P)
    (hComm : Control I.P (cutoffLastCommutator I ϰ Q k l)
      (timeNorm I ϰ (-thetaOf ϰ)) 1 A)
    (hPrincipal : Control I.P (cutoffLastPrincipal I ϰ Q k l)
      (timeNorm I ϰ (-thetaOf ϰ)) 1 B) :
    Control I.P (renorm23 I ϰ Q k l) (timeNorm I ϰ (-thetaOf ϰ)) 1 (A + B) := by
  let N := timeNorm (F := Y₂) I ϰ (-thetaOf ϰ)
  let X := renorm23 I ϰ Q k l
  let U := cutoffLastCommutator I ϰ Q k l
  let V := cutoffLastPrincipal I ϰ Q k l
  have hr' : 1 ≤ ofReal (rOf ϰ) := ENNReal.one_le_ofReal.2 hr
  have hAdd (f g : ℝ → Torus2 → Y₂) : N (f + g) ≤ N f + N g :=
    timeRegLrENorm_add_le I.T (-thetaOf ϰ) hr' f g
  have hCongr {f g : ℝ → Torus2 → Y₂} (h : ∀ t ∈ Ioc 0 I.T, f t = g t) :
      N f = N g := timeRegLrENorm_congr_of_neg _ (neg_neg_of_pos hθ) h
  have hEq : ∀ᵐ ω ∂I.P, ∀ m t, t ∈ Ioc 0 I.T → X ω m t = (U ω m + V ω m) t := by
    filter_upwards [hTrip] with ω hω
    intro m t ht
    funext x
    exact renorm23_eq_cutoffLastCommutator_add_principal I ϰ Q k l ω m t x
      (hω m t ht x) (hPara m t ht x)
  have hSup : AEMeasurable (fun ω => ⨆ m, N (X ω m)) I.P := AEMeasurable.iSup hMeas
  refine ⟨⟨hSup, fun p hp => ?_⟩, hMeas, ?_⟩
  · let J (ω : Ω) := ⨆ m, N (U ω m)
    let K (ω : Ω) := ⨆ m, N (V ω m)
    have hDom : ∀ᵐ ω ∂I.P, (⨆ m, N (X ω m)) ≤ J ω + K ω := by
      filter_upwards [hEq] with ω hω
      refine iSup_le fun m => ?_
      rw [hCongr (hω m)]
      exact (hAdd _ _).trans (add_le_add (le_iSup (fun j => N (U ω j)) m)
        (le_iSup (fun j => N (V ω j)) m))
    have hp₁ : 1 ≤ ofReal p := ENNReal.one_le_ofReal.2 (by linarith)
    calc
      _ ≤ eLpNorm (J + K) (ofReal p) I.P := eLpNorm_mono_enorm_ae hSup.aestronglyMeasurable
        (hDom.mono fun _ h => by simpa only [Pi.add_apply, enorm_eq_self] using h)
      _ ≤ eLpNorm J (ofReal p) I.P + eLpNorm K (ofReal p) I.P := eLpNorm_add_le hp₁
      _ ≤ _ := by
        rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
        exact add_le_add (hComm.1.2 p hp) (hPrincipal.1.2 p hp)
  · filter_upwards [hEq, hComm.2.2, hPrincipal.2.2] with ω hω hU hV
    have hSum := hU.add hV
    rw [add_zero] at hSum
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum (fun _ => zero_le)
    intro mm
    have he : N (X ω mm.1 - X ω mm.2) =
        N ((U ω mm.1 + V ω mm.1) - (U ω mm.2 + V ω mm.2)) := by
      apply hCongr
      intro t ht
      simp only [Pi.sub_apply, hω mm.1 t ht, hω mm.2 t ht]
    change N (X ω mm.1 - X ω mm.2) ≤ N (U ω mm.1 - U ω mm.2) + N (V ω mm.1 - V ω mm.2)
    rw [he, add_sub_add_comm]
    exact hAdd _ _

/-- Internal. The low-inner-band frequency factor is summable using only the
outer resonance inequality. No support claim is needed before taking expectation. -/
theorem cutoffLast_low_frequency_gain {ϰ K L M N : ℝ}
    (hϰ : ϰ ∈ Ioo (0 : ℝ) (1 / 2)) (hK : 1 ≤ K) (hL : 1 ≤ L) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hKL : L ^ (1 - thetaOf ϰ) ≤ K) (hMK : M ≤ K ^ reg1Of ϰ) :
    let κ := kappaOf ϰ
    let θ := thetaOf ϰ
    let g := reg1Of ϰ
    K ^ (-1 - 2 * θ) * L ^ (1 + κ) * M ^ (1 - g + κ) * N ^ (-κ) ≤
      (max K (max L (max M N))) ^ (-κ) := by
  intro κ θ g
  have hϰ₁ : ϰ ≤ 1 := hϰ.2.le.trans (by norm_num)
  have hθ₀ : 0 ≤ θ := pow_nonneg hϰ.1.le _
  have hθ₁ : θ ≤ 1 / 8 := by
    calc
      θ ≤ ϰ ^ (3 : ℕ) := pow_le_pow_of_le_one hϰ.1.le hϰ₁ (by decide)
      _ ≤ (1 / 2 : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ hϰ.1.le hϰ.2.le _
      _ = _ := by norm_num
  have hg : g = θ ^ (2 : ℕ) := by simp [g, θ, reg1Of, thetaOf, ← pow_mul]
  have hκ : κ = g ^ (2 : ℕ) := by simp [κ, g, kappaOf, reg1Of, ← pow_mul]
  have hgs : g ≤ θ / 8 := by
    rw [hg, pow_two]
    linarith [mul_le_mul_of_nonneg_left hθ₁ hθ₀]
  have hg₀ : 0 ≤ g := by rw [hg]; exact sq_nonneg θ
  have hg₁ : g ≤ 1 := by linarith
  have hκ₀ : 0 ≤ κ := by rw [hκ]; exact sq_nonneg g
  have hκg : κ ≤ g := by
    rw [hκ, pow_two]
    exact mul_le_of_le_one_right hg₀ hg₁
  have hθD : 0 < 1 - θ := by linarith
  have hgκ : 0 ≤ 1 - g + κ := by linarith
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hLexp : (1 + κ) / (1 - θ) ≤ 1 + 3 * θ / 2 := by
    apply (div_le_iff₀ hθD).2
    nlinarith only [hκg, hg, hgs, hθ₀]
  have hGexp : g * (1 - g + κ) ≤ g := mul_le_of_le_one_right hg₀ (by linarith)
  have hExp : -1 - 2 * θ + (1 + κ) / (1 - θ) + g * (1 - g + κ) ≤ -2 * κ := by
    linarith only [hGexp, hLexp, hgs, hκg, hθ₀]
  have hLpow : L ^ (1 + κ) ≤ K ^ ((1 + κ) / (1 - θ)) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hL₀.le _) hKL
      (div_nonneg (by linarith : 0 ≤ 1 + κ) hθD.le)
    rw [← Real.rpow_mul hL₀.le, mul_div_cancel₀ _ hθD.ne'] at h
    exact h
  have hMpow : M ^ (1 - g + κ) ≤ K ^ (g * (1 - g + κ)) := by
    rw [Real.rpow_mul hK₀.le]
    exact Real.rpow_le_rpow (zero_le_one.trans hM) hMK hgκ
  have hLK : L ≤ K ^ (2 : ℕ) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hL₀.le _) hKL
      (one_div_nonneg.mpr hθD.le)
    rw [← Real.rpow_mul hL₀.le, mul_one_div_cancel hθD.ne', Real.rpow_one] at h
    exact h.trans ((Real.rpow_le_rpow_of_exponent_le hK
      ((div_le_iff₀ hθD).2 (by linarith : (1 : ℝ) ≤ 2 * (1 - θ)))).trans_eq
      (Real.rpow_natCast K 2))
  have hMle : M ≤ K := hMK.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hK hg₁)
  have hKK : K ≤ K ^ (2 : ℕ) := by nlinarith
  have hMax : max K (max L (max M N)) ≤ max (K ^ (2 : ℕ)) N :=
    max_le (hKK.trans (le_max_left _ _))
      (max_le (hLK.trans (le_max_left _ _))
        (max_le ((hMle.trans hKK).trans (le_max_left _ _)) (le_max_right _ _)))
  have hTensorScale : K ^ (-2 * κ) * N ^ (-κ) ≤ (max (K ^ (2 : ℕ)) N) ^ (-κ) := by
    have he : K ^ (-2 * κ) = (K ^ (2 : ℕ)) ^ (-κ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hK₀.le]
      norm_num
    rw [he]
    rcases le_total (K ^ (2 : ℕ)) N with h | h
    · rw [max_eq_right h]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hN₀.le _)
        (Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ hK) (neg_nonpos.mpr hκ₀))
    · rw [max_eq_left h]
      exact mul_le_of_le_one_right (Real.rpow_nonneg (sq_nonneg K) _)
        (Real.rpow_le_one_of_one_le_of_nonpos hN (neg_nonpos.mpr hκ₀))
  calc
    _ ≤ K ^ (-1 - 2 * θ) * K ^ ((1 + κ) / (1 - θ)) * K ^ (g * (1 - g + κ)) *
        N ^ (-κ) := by gcongr
    _ ≤ K ^ (-2 * κ) * N ^ (-κ) := by
      rw [← Real.rpow_add hK₀, ← Real.rpow_add hK₀]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hK hExp)
        (Real.rpow_nonneg hN₀.le _)
    _ ≤ _ := hTensorScale.trans (Real.rpow_le_rpow_of_nonpos
      (hK₀.trans_le (le_max_left _ _)) hMax (neg_nonpos.mpr hκ₀))

private theorem last_solBlock_rescale (I : Inputs S χ Ω) {ϰ a b D : ℝ} (hD : 0 < D)
    (f : ℝ → Torus2 → Y) :
    solBlockNorm (yAct S) I.B I.T a 0 D f ≤
      ofReal (D ^ (a - b)) * modSolBlockNorm (yAct S) I.B ϰ I.T b D f := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (show
    solBlockNorm (yAct S) I.B I.T b 0 D f ≤
      modSolBlockNorm (yAct S) I.B ϰ I.T b D f from le_self_add) bot_le)
  by_cases h : IsParabolicC10On (yAct S) I.B I.T f
  · simp only [solBlockNorm, ite_eq_left h, ENNReal.mul_iSup]
    refine iSup_mono fun j => le_of_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hD.le _), ← Real.rpow_add hD]
    congr 3
    ring
  · simp only [solBlockNorm, ite_eq_right h, ENNReal.mul_top
      (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hD _)).ne', le_rfl]

private theorem last_square_of_moment {P : Measure Ω} {U : Ω → ℝ≥0∞} {A : ℝ}
    (hA : 0 ≤ A) (hU : Moment P U 1 A) :
    (∫⁻ ω, U ω ^ (2 : ℕ) ∂P) ≤ ofReal (2 * A ^ 2) := by
  have h := hU.2 2 le_rfl
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ofReal_ne_top
    hU.1.aestronglyMeasurable, ENNReal.toReal_ofReal (by norm_num)] at h
  have hpow (x : ℝ≥0∞) : x ^ (2 : ℝ) = x ^ (2 : ℕ) := ENNReal.rpow_natCast x 2
  simp only [enorm_eq_self, hpow] at h
  have h' : ((∫⁻ ω, U ω ^ (2 : ℕ) ∂P) ^ ((2 : ℝ)⁻¹)) ^
      (2 : ℕ) ≤ (ofReal (A * (2 : ℝ) ^ (1 / 2 : ℝ))) ^ (2 : ℕ) := by
    exact pow_le_pow_left' (by simpa only [Nat.cast_one, one_div] using h) 2
  rw [← ENNReal.rpow_mul_natCast, ← ENNReal.ofReal_pow (by positivity)] at h'
  have he : (A * (2 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = 2 * A ^ (2 : ℕ) := by
    rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by norm_num)]
    ring
  simpa only [Nat.cast_ofNat, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
    ENNReal.rpow_one, he] using h'

local notation "d" => (fun j : ℕ => (2 : ℝ) ^ j)

/-- Internal. A uniform pointwise majorant for every low-side contracted row. Only the
uncontracted noise uses a random norm. The two contracted norms are integrated in L². -/
theorem cutoffLastLowBand_pointwise_bound (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (hQ : IsYEquivariant S Q) :
    UniformBound S χ (fun I ϰ C =>
      let U (ω : _) := ⨆ m, modSolNorm (yAct S) I.B ϰ I.T (-kappaOf ϰ)
        ((I.D ϰ ω m).ansatz.linear)
      ∀ k l : Fin 2, ∀ᵐ ω ∂I.P, ∀ m t, t ∈ Ioc 0 I.T → ∀ x : Torus2,
        ∀ i : ParacontrolledResonantPairs I.T (thetaOf ϰ) × ℕ × ℕ,
          lowDyadicScale I.T ≤ d i.2.1 → lowDyadicScale I.T ≤ d i.2.2 →
          cutoffLastIsLow i →
          ‖cutoffLastContractedBand I ϰ Q k l m i ω t x‖ₑ ≤ ofReal (rawScale I.T ϰ C 2) *
            U ω * ofReal ((max (d i.1.1.1) (max (d i.1.1.2) (max (d i.2.1) (d i.2.2)))) ^
              (-kappaOf ϰ))) := by
  have hRows := cutoffLastCommutatorBand_low_bound S hχ Q hQ
  have hMod := cutoffLinearModSolNorm_control S hχ
  have hExp := eventually_cutoffLastCommutator_expand S hχ Q
  unfold UniformBound at hRows hMod ⊢
  filter_upwards [hRows, hMod, hExp] with C₀ hRows hMod hExp
  have hsmall : ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), ϰ ∈ Ioo (0 : ℝ) (1 / 2) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with ϰ h₀ h₁
    exact ⟨h₀, h₁⟩
  filter_upwards [hRows, hMod, hExp, hsmall] with ϰ hRows hMod hExp hϰ
  obtain ⟨T₁, hT₁, A, hA, hRows⟩ := hRows
  obtain ⟨T₂, hT₂, B, hB, hMod⟩ := hMod
  have hϰ₁ : ϰ < 1 := hϰ.2.trans (by norm_num)
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  have hκ₁ : kappaOf ϰ < 1 := pow_lt_one₀ hϰ.1.le hϰ₁ (by decide)
  have hθ : thetaOf ϰ ≤ 1 / 2 := (pow_le_of_le_one hϰ.1.le hϰ₁.le (by decide)).trans hϰ.2.le
  have hLambda : lambda1Of ϰ ≤ 1 := by
    simpa only [lambda1Of, one_pow] using (sq_le_sq₀ hϰ.1.le zero_le_one).2 hϰ₁.le
  have hg : 0 ≤ reg1Of ϰ := pow_nonneg hϰ.1.le _
  let C := A * (2 * B ^ 2)
  refine ⟨min T₁ T₂, ⟨lt_min hT₁.1 hT₂.1, (min_le_left _ _).trans hT₁.2⟩,
    C, by dsimp only [C]; positivity, ?_⟩
  intro Ω _ I hI U k l
  have hI₁ := last_admissible_mono I hI (min_le_left T₁ T₂)
  have hI₂ := last_admissible_mono I hI (min_le_right T₁ T₂)
  have hT : 0 < I.T := hI.2.2.1.1
  have hT' : I.T ≤ 1 := hI₁.2.2.1.2.trans (hT₁.2.trans (by norm_num))
  have hModU : Moment I.P U 1 (rawScale I.T ϰ B 1) := (hMod I hI₂).1
  have hU₂ : (∫⁻ η, U η ^ (2 : ℕ) ∂I.P) ≤ ofReal (rawScale I.T ϰ (2 * B ^ 2) 2) := by
    refine (last_square_of_moment (A := rawScale I.T ϰ B 1) (by unfold rawScale; positivity)
      hModU).trans_eq ?_
    simp only [rawScale, Nat.cast_one, one_mul, Nat.cast_ofNat]
    change ofReal (2 * (B * I.T ^ (-(lambda1Of ϰ / 2))) ^ (2 : ℕ)) =
      ofReal ((2 * B ^ (2 : ℕ)) * I.T ^ (-(2 * lambda1Of ϰ / 2)))
    rw [mul_pow, ← Real.rpow_mul_natCast hT.le,
      show (-(lambda1Of ϰ / 2)) * ((2 : ℕ) : ℝ) = -(2 * lambda1Of ϰ / 2) by push_cast; ring,
      mul_assoc]
  have hBlock (ω : Ω) (m j : ℕ) (hj : lowDyadicScale I.T ≤ d j) :
      modSolBlockNorm (yAct S) I.B ϰ I.T (-kappaOf ϰ) (d j)
        ((I.D ϰ ω m).ansatz.linear j) ≤ U ω := by
    refine le_trans ?_ (le_iSup (fun m => modSolNorm (yAct S) I.B ϰ I.T (-kappaOf ϰ)
      ((I.D ϰ ω m).ansatz.linear)) m)
    exact le_iSup_of_le j (le_iSup_of_le hj le_rfl)
  filter_upwards [hExp I hT₁.2 hκ hκ₁ hθ hI₁ k l] with ω hω m t ht x i hM hN hi
  let K := d i.1.1.1
  let L := d i.1.1.2
  let M := d i.2.1
  let N := d i.2.2
  let θ := thetaOf ϰ
  let κ := kappaOf ϰ
  let g := reg1Of ϰ
  let w := ofReal ((max K (max L (max M N))) ^ (-κ))
  let X (η : Ω) := cutoffLastCommutatorBand I ϰ Q k l m
    i.1.1.1 i.1.1.2 i.2.1 i.2.2 ω η t x
  have hInt : Integrable X I.P := (hω m t ht x).2.1 i
  have hMp : M ≤ K ^ g := hi.trans (Real.rpow_le_rpow (by positivity) (min_le_left _ _) hg)
  have hOne (j : ℕ) : 1 ≤ d j := one_le_pow₀ (by norm_num)
  have hScale := cutoffLast_low_frequency_gain hϰ (hOne i.1.1.1) (hOne i.1.1.2)
    (hOne i.2.1) (hOne i.2.2) (le_of_lt (lt_of_not_ge i.1.2.2.2.1)) hMp
  have hTpow : I.T ^ ((1 - lambda1Of ϰ) / 2) ≤ 1 :=
    Real.rpow_le_one hT.le hT' (by linarith)
  have hDom (η : Ω) : ‖X η‖ₑ ≤ (ofReal A * U ω * w) * U η ^ 2 := by
    have h := hRows I hI₁ k l m i.1.1.1 i.1.1.2 i.2.1 i.2.2
      i.1.2.1 hM hN hi ω η t ht x
    have hW : solBlockNorm (yAct S) I.B I.T (1 - g) 0 M ((I.D ϰ ω m).ansatz.linear i.2.1) ≤
        ofReal (M ^ (1 - g + κ)) * U ω := by
      simpa only [sub_neg_eq_add] using
        (last_solBlock_rescale I (ϰ := ϰ) (a := 1 - g) (b := -κ) (by positivity : 0 < M)
          ((I.D ϰ ω m).ansatz.linear i.2.1)).trans
            (mul_le_mul_of_nonneg_left (hBlock ω m i.2.1 hM) bot_le)
    have hL := hBlock η m i.1.1.2 i.1.2.2.1
    have hN' := hBlock η m i.2.2 hN
    calc
      ‖X η‖ₑ ≤ ofReal A * 1 * ofReal (K ^ (-1 - 2 * θ)) * ofReal (N ^ (-κ)) *
          (ofReal (M ^ (1 - g + κ)) * U ω) * U η * (ofReal (L ^ (1 + κ)) * U η) := by
        refine h.trans ?_
        rw [← ofReal_one]
        gcongr
      _ = ofReal A * U ω *
          ofReal (K ^ (-1 - 2 * θ) * L ^ (1 + κ) * M ^ (1 - g + κ) * N ^ (-κ)) *
            U η ^ 2 := by
        simp only [mul_one, pow_two,
          ENNReal.ofReal_mul (by positivity : 0 ≤ K ^ (-1 - 2 * θ) * L ^ (1 + κ) * M ^
            (1 - g + κ)),
          ENNReal.ofReal_mul (by positivity : 0 ≤ K ^ (-1 - 2 * θ) * L ^ (1 + κ)),
          ENNReal.ofReal_mul (by positivity : 0 ≤ K ^ (-1 - 2 * θ))]
        ac_rfl
      _ ≤ _ := by
        gcongr
        exact ofReal_le_ofReal hScale
  calc
    ‖cutoffLastContractedBand I ϰ Q k l m i ω t x‖ₑ ≤ ∫⁻ η, ‖X η‖ₑ ∂I.P :=
      enorm_integral_le_lintegral_enorm X
    _ ≤ ∫⁻ η, (ofReal A * U ω * w) * U η ^ 2 ∂I.P := lintegral_mono hDom
    _ = (ofReal A * U ω * w) * ∫⁻ η, U η ^ 2 ∂I.P :=
      lintegral_const_mul'' _ (hModU.1.pow_const _)
    _ ≤ (ofReal A * U ω * w) * ofReal (rawScale I.T ϰ (2 * B ^ 2) 2) :=
      mul_le_mul_of_nonneg_left hU₂ bot_le
    _ = _ := by
      change _ = ofReal (rawScale I.T ϰ C 2) * U ω * w
      have he : ofReal (rawScale I.T ϰ C 2) =
          ofReal A * ofReal (rawScale I.T ϰ (2 * B ^ 2) 2) := by
        rw [← ENNReal.ofReal_mul hA.le]
        simp only [C, rawScale, mul_assoc]
      rw [he]
      ac_rfl

private noncomputable def lastBandWeight {T ϰ : ℝ}
    (i : ParacontrolledResonantPairs T (thetaOf ϰ) × ℕ × ℕ) : ℝ≥0∞ :=
  ofReal ((max (d i.1.1.1) (max (d i.1.1.2) (max (d i.2.1) (d i.2.2)))) ^ (-kappaOf ϰ))

private theorem lastBandWeight_summable {ϰ : ℝ} (hκ : 0 < kappaOf ϰ) :
    ∃ B > (0 : ℝ), ∀ T : ℝ,
      (∑' i : ParacontrolledResonantPairs T (thetaOf ϰ) × ℕ × ℕ, lastBandWeight i) ≤ ofReal B := by
  let q := ofReal ((2 : ℝ) ^ (-kappaOf ϰ / 4))
  have hq : q < 1 := ofReal_lt_one.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  obtain ⟨hSum, hFin⟩ := cutoffWick_tsum_pow_max_four_le hq
  let B := ((1 - q)⁻¹ ^ 4).toReal + 1
  refine ⟨B, by dsimp only [B]; positivity, fun T => ?_⟩
  let R := ParacontrolledResonantPairs T (thetaOf ϰ) × ℕ × ℕ
  let f (i : R) : ℕ × ℕ × ℕ × ℕ := (i.1.1.1, i.1.1.2, i.2.1, i.2.2)
  have hf : Function.Injective f := by
    intro a b h
    have hx := Prod.mk.inj h
    have hy := Prod.mk.inj hx.2
    exact Prod.ext (Subtype.ext (Prod.ext hx.1 hy.1)) hy.2
  let G (j : ℕ × ℕ × ℕ × ℕ) := (q ^ 4) ^ max j.1 (max j.2.1 (max j.2.2.1 j.2.2.2))
  have hPow : Monotone d := fun _ _ h => pow_le_pow_right₀ (by norm_num) h
  have he (i : R) : lastBandWeight i = G (f i) := by
    unfold lastBandWeight
    rw [← hPow.map_max, ← hPow.map_max, ← hPow.map_max]
    let j := max i.1.1.1 (max i.1.1.2 (max i.2.1 i.2.2))
    change ofReal ((d j) ^ (-kappaOf ϰ)) = (q ^ 4) ^ j
    have hq4 : q ^ (4 : ℕ) = ofReal ((2 : ℝ) ^ (-kappaOf ϰ)) := by
      dsimp only [q]
      rw [← ofReal_pow (by positivity), ← Real.rpow_mul_natCast (by norm_num)]
      congr 2
      push_cast
      ring
    rw [hq4, ← ofReal_pow (by positivity), ← Real.rpow_mul_natCast (by norm_num),
      ← Real.rpow_natCast_mul (by norm_num), mul_comm]
  calc
    _ = ∑' i : R, G (f i) := tsum_congr he
    _ ≤ ∑' j, G j := tsum_comp_le_tsum_of_injective hf G
    _ ≤ (1 - q)⁻¹ ^ 4 := hSum
    _ ≤ ofReal B := by
      rw [← ENNReal.ofReal_toReal hFin]
      exact ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)

open Classical in
/-- Internal. The low side of the subtracted contraction at one cutoff. -/
@[expose] noncomputable def cutoffLastLowSum (I : Inputs S χ Ω) (ϰ : ℝ)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (ω : Ω) (m : ℕ) (t : ℝ) (x : Torus2) : Y₂ :=
  ∑ i ∈ (cutoffLastBandIndices I.T ϰ m).filter cutoffLastIsLow,
    cutoffLastContractedBand I ϰ Q k l m i ω t x

/-- Internal. The summed low side is uniformly dominated on one full-measure event
by a degree-one random variable from Job 4. -/
theorem cutoffLastLowSum_pointwise_bound (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (hQ : IsYEquivariant S Q) :
    UniformBound S χ (fun I ϰ C =>
      let U (ω : _) := ⨆ m, modSolNorm (yAct S) I.B ϰ I.T (-kappaOf ϰ)
        ((I.D ϰ ω m).ansatz.linear)
      ∀ k l : Fin 2, ∀ᵐ ω ∂I.P, ∀ m t, t ∈ Ioc 0 I.T → ∀ x : Torus2,
        ‖cutoffLastLowSum I ϰ Q k l ω m t x‖ₑ ≤ ofReal (rawScale I.T ϰ C 2) * U ω) := by
  classical
  have hLow := cutoffLastLowBand_pointwise_bound S hχ Q hQ
  unfold UniformBound at hLow ⊢
  filter_upwards [hLow] with C₀ hLow
  have hpos : ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), ϰ ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  filter_upwards [hLow, hpos] with ϰ hLow hϰ
  have hϰ₀ : 0 < ϰ := hϰ
  obtain ⟨B, hB, hWeight⟩ := lastBandWeight_summable (pow_pos hϰ₀ _ : 0 < kappaOf ϰ)
  obtain ⟨T₀, hT₀, A, hA, hLow⟩ := hLow
  refine ⟨T₀, hT₀, A * B, mul_pos hA hB, ?_⟩
  intro Ω _ I hI U k l
  filter_upwards [hLow I hI k l] with ω hω m t ht x
  let s := (cutoffLastBandIndices I.T ϰ m).filter cutoffLastIsLow
  let F i := cutoffLastContractedBand I ϰ Q k l m i ω t x
  have hLe i (hi : i ∈ s) :
      ‖F i‖ₑ ≤ ofReal (rawScale I.T ϰ A 2) * U ω * lastBandWeight i := by
    obtain ⟨hcap, hl⟩ := Finset.mem_filter.1 hi
    have hp := Finset.mem_product.1 (Finset.mem_product.1 hcap).2
    exact hω m t ht x i (Finset.mem_filter.1 hp.1).2 (Finset.mem_filter.1 hp.2).2 hl
  have hSum : (∑ i ∈ s, lastBandWeight i) ≤ ofReal B := by
    refine le_trans ?_ (hWeight I.T)
    rw [tsum_eq_iSup_sum]
    exact le_iSup (fun r => ∑ i ∈ r, lastBandWeight i) s
  change ‖∑ i ∈ s, F i‖ₑ ≤ _
  calc
    _ ≤ ∑ i ∈ s, ‖F i‖ₑ := enorm_sum_le s F
    _ ≤ ∑ i ∈ s, ofReal (rawScale I.T ϰ A 2) * U ω * lastBandWeight i := Finset.sum_le_sum hLe
    _ = (ofReal (rawScale I.T ϰ A 2) * U ω) * ∑ i ∈ s, lastBandWeight i :=
      by rw [Finset.mul_sum]
    _ ≤ (ofReal (rawScale I.T ϰ A 2) * U ω) * ofReal B :=
      mul_le_mul_of_nonneg_left hSum bot_le
    _ = _ := by
      rw [mul_right_comm, ← ENNReal.ofReal_mul (by
        unfold rawScale
        exact mul_nonneg hA.le (Real.rpow_nonneg hI.2.2.1.1.le _))]
      congr 2
      unfold rawScale
      ring

/-- Internal. Every fixed commutator band is unchanged once its three noise cutoffs
are on the plateau. -/
theorem cutoffLastContractedBand_eq_of_plateau (I : Inputs S χ Ω) (ϰ : ℝ)
    (hχ : χ ∈ dyadicCutoffClass) (hρ : I.ρ ∈ mollifierClass)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2)
    (i : ParacontrolledResonantPairs I.T (thetaOf ϰ) × ℕ × ℕ) {m n : ℕ}
    (hm : max i.1.1.2 (max i.2.1 i.2.2) + 3 ≤ m)
    (hn : max i.1.1.2 (max i.2.1 i.2.2) + 3 ≤ n) (ω : Ω) :
    cutoffLastContractedBand I ϰ Q k l m i ω = cutoffLastContractedBand I ϰ Q k l n i ω := by
  have hLinear (a : Ω) {j : ℕ} (hj : j ≤ max i.1.1.2 (max i.2.1 i.2.2)) :
      (I.D ϰ a m).ansatz.linear j = (I.D ϰ a n).ansatz.linear j := by
    funext t x
    rw [cutoffLinear_eq_raw I hχ hρ, cutoffLinear_eq_raw I hχ hρ]
    simp only [cutoffLinearConn, cutoffLinearHiggs,
      cutoffLinearBlock_eq_unregulated _ _ hχ hρ ((Nat.add_le_add_right hj 3).trans hm),
      cutoffLinearBlock_eq_unregulated _ _ hχ hρ ((Nat.add_le_add_right hj 3).trans hn)]
  funext t x
  unfold cutoffLastContractedBand
  apply integral_congr_ae
  filter_upwards with η
  unfold cutoffLastCommutatorBand
  rw [hLinear ω ((le_max_left _ _).trans (le_max_right _ _)),
    hLinear η ((le_max_right _ _).trans (le_max_right _ _)), hLinear η (le_max_left _ _)]

private theorem last_tendsto_pointwise_sum {A D E : Type*} [NormedAddCommGroup E]
    (s : ℕ → Finset A) (f : ℕ → A → D → E) (w : A → ℝ≥0∞)
    (hw : (∑' i, w i) ≠ ⊤) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hDom : ∀ m i, i ∈ s m → ∀ z, ‖f m i z‖ₑ ≤ B * w i)
    (hPlateau : ∀ i, ∃ n : ℕ, ∀ m ≥ n, (i ∈ s m ↔ i ∈ s n) ∧ f m i = f n i) :
    Tendsto (fun mm : ℕ × ℕ =>
      ⨆ z : D, ‖(∑ i ∈ s mm.1, f mm.1 i z) - ∑ i ∈ s mm.2, f mm.2 i z‖ₑ) atTop (𝓝 0) := by
  classical
  let F (m : ℕ) (i : A) := if i ∈ s m then f m i else 0
  have hF (m : ℕ) (i : A) (z : D) : ‖F m i z‖ₑ ≤ B * w i := by
    by_cases hi : i ∈ s m
    · simpa only [F, ite_eq_left hi] using hDom m i hi z
    · simp [F, hi]
  have hTail := ENNReal.tendsto_tsum_compl_atTop_zero (f := w) hw
  have hTail' : Tendsto (fun r : Finset A => (2 * B) * ∑' i : {i // i ∉ r}, w i) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hTail
      (Or.inr (ENNReal.mul_ne_top (by norm_num) hB))
  apply ENNReal.tendsto_atTop_zero.2
  intro ε hε
  obtain ⟨r, hr⟩ := ((tendsto_order.1 hTail').2 ε hε).exists
  choose n hn using hPlateau
  let n₀ := r.sup n
  refine ⟨(n₀, n₀), fun mm hmm => ?_⟩
  let v := s mm.1 ∪ s mm.2
  have hExtend (m : ℕ) (hm : s m ⊆ v) (z : D) :
      (∑ i ∈ s m, f m i z) = ∑ i ∈ v, F m i z := by
    calc
      _ = ∑ i ∈ s m, F m i z :=
        Finset.sum_congr rfl fun i hi => by simp only [F, ite_eq_left hi]
      _ = _ := Finset.sum_subset hm fun i _ hi => by simp only [F, ite_eq_right hi, Pi.zero_apply]
  refine iSup_le fun z => ?_
  rw [hExtend mm.1 Finset.subset_union_left, hExtend mm.2 Finset.subset_union_right,
    ← Finset.sum_sub_distrib]
  have hRemove : (∑ i ∈ v \ r, (F mm.1 i z - F mm.2 i z)) =
      ∑ i ∈ v, (F mm.1 i z - F mm.2 i z) := by
    refine Finset.sum_subset Finset.sdiff_subset fun i hi hnr => ?_
    have hir : i ∈ r := by
      by_contra h
      exact hnr (Finset.mem_sdiff.2 ⟨hi, h⟩)
    have hni : n i ≤ n₀ := Finset.le_sup hir
    have he (m : ℕ) (hm : n i ≤ m) : F m i = F (n i) i := by
      obtain ⟨hmem, hf⟩ := hn i m hm
      by_cases h : i ∈ s (n i)
      · simp only [F, ite_eq_left h, ite_eq_left (hmem.2 h), hf]
      · simp only [F, ite_eq_right h, ite_eq_right (fun hm => h (hmem.1 hm))]
    rw [he _ (hni.trans hmm.1), he _ (hni.trans hmm.2), sub_self]
  rw [← hRemove]
  have hSumTail : (∑ i ∈ v \ r, w i) ≤ ∑' i : {i // i ∉ r}, w i := by
    let S := ({i | i ∉ r} : Set A)
    change _ ≤ ∑' i : S, w i
    rw [tsum_subtype S w, tsum_eq_iSup_sum]
    refine le_iSup_of_le (v \ r) (Finset.sum_le_sum fun i hi => ?_)
    rw [indicator_of_mem (show i ∈ S from (Finset.mem_sdiff.1 hi).2)]
  calc
    _ ≤ ∑ i ∈ v \ r, ‖F mm.1 i z - F mm.2 i z‖ₑ := enorm_sum_le _ _
    _ ≤ ∑ i ∈ v \ r, (2 * B) * w i := by
      apply Finset.sum_le_sum
      intro i _
      rw [two_mul, add_mul]
      exact enorm_sub_le.trans (add_le_add (hF _ _ _) (hF _ _ _))
    _ = (2 * B) * ∑ i ∈ v \ r, w i := by rw [Finset.mul_sum]
    _ ≤ (2 * B) * ∑' i : {i // i ∉ r}, w i := mul_le_mul_of_nonneg_left hSumTail bot_le
    _ ≤ ε := hr.le

/-- Internal. The low-side sum is almost surely uniformly Cauchy on the whole
positive time slab. Each finite collection of band terms eventually stabilizes. -/
theorem cutoffLastLowSum_uniform_cauchy (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (hQ : IsYEquivariant S Q) :
    UniformBound S χ (fun I ϰ _ =>
      ∀ k l : Fin 2, ∀ᵐ ω ∂I.P, Tendsto (fun mm : ℕ × ℕ =>
        ⨆ t ∈ Ioc 0 I.T, ⨆ x : Torus2,
          ‖cutoffLastLowSum I ϰ Q k l ω mm.1 t x -
            cutoffLastLowSum I ϰ Q k l ω mm.2 t x‖ₑ) atTop (𝓝 0)) := by
  classical
  have hLow := cutoffLastLowBand_pointwise_bound S hχ Q hQ
  have hMod := cutoffLinearModSolNorm_control S hχ
  unfold UniformBound at hLow hMod ⊢
  filter_upwards [hLow, hMod] with C₀ hLow hMod
  have hpos : ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), ϰ ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  filter_upwards [hLow, hMod, hpos] with ϰ hLow hMod hϰ
  have hϰ₀ : 0 < ϰ := hϰ
  obtain ⟨_, _, hWeight⟩ := lastBandWeight_summable (pow_pos hϰ₀ _ : 0 < kappaOf ϰ)
  obtain ⟨T₁, hT₁, A, hA, hLow⟩ := hLow
  obtain ⟨T₂, hT₂, C, hC, hMod⟩ := hMod
  refine ⟨min T₁ T₂, ⟨lt_min hT₁.1 hT₂.1, (min_le_left _ _).trans hT₁.2⟩, A, hA, ?_⟩
  intro Ω _ I hI k l
  let U (ω : Ω) := ⨆ m, modSolNorm (yAct S) I.B ϰ I.T (-kappaOf ϰ)
    ((I.D ϰ ω m).ansatz.linear)
  have hMom := (hMod I (last_admissible_mono I hI (min_le_right _ _))).1
  change Moment I.P U 1 _ at hMom
  have hFin : ∀ᵐ ω ∂I.P, U ω < ⊤ := by
    have h := last_square_of_moment (A := rawScale I.T ϰ C 1)
      (by unfold rawScale; exact mul_nonneg hC.le (Real.rpow_nonneg hI.2.2.1.1.le _)) hMom
    have h' := (h.trans_lt ofReal_lt_top).ne
    have hm : AEMeasurable (fun ω => U ω ^ (2 : ℕ)) I.P := hMom.1.pow_const _
    have hPow := ae_lt_top' hm h'
    filter_upwards [hPow] with ω hω
    exact lt_top_iff_ne_top.2 fun he => by simp [he] at hω
  filter_upwards [hFin, hLow I (last_admissible_mono I hI (min_le_left _ _)) k l] with ω hU hω
  let s (m : ℕ) := (cutoffLastBandIndices I.T ϰ m).filter cutoffLastIsLow
  let R := ParacontrolledResonantPairs I.T (thetaOf ϰ) × ℕ × ℕ
  let D := Ioc (0 : ℝ) I.T × Torus2
  let F (m : ℕ) (i : R) (z : D) := cutoffLastContractedBand I ϰ Q k l m i ω z.1 z.2
  let B := ofReal (rawScale I.T ϰ A 2) * U ω
  have hD (m : ℕ) (i : R) (hi : i ∈ s m) (z : D) :
      ‖F m i z‖ₑ ≤ B * lastBandWeight i := by
    obtain ⟨hcap, hl⟩ := Finset.mem_filter.1 hi
    have hp := Finset.mem_product.1 (Finset.mem_product.1 hcap).2
    exact hω m z.1 z.1.2 z.2 i (Finset.mem_filter.1 hp.1).2 (Finset.mem_filter.1 hp.2).2 hl
  have hPlateau (i : R) : ∃ n : ℕ, ∀ m ≥ n, (i ∈ s m ↔ i ∈ s n) ∧ F m i = F n i := by
    let n := max i.1.1.1 (max i.1.1.2 (max i.2.1 i.2.2)) + 3
    refine ⟨n, fun m hm => ?_⟩
    have hK : i.1.1.1 ≤ max i.1.1.1 (max i.1.1.2 (max i.2.1 i.2.2)) := le_max_left _ _
    have hLMN : max i.1.1.2 (max i.2.1 i.2.2) ≤
        max i.1.1.1 (max i.1.1.2 (max i.2.1 i.2.2)) := le_max_right _ _
    have hL : i.1.1.2 ≤ max i.1.1.2 (max i.2.1 i.2.2) := le_max_left _ _
    have hM : i.2.1 ≤ max i.1.1.2 (max i.2.1 i.2.2) :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hN : i.2.2 ≤ max i.1.1.2 (max i.2.1 i.2.2) :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hMem (a : ℕ) (ha : n ≤ a) :
        i ∈ s a ↔ (lowDyadicScale I.T ≤ d i.2.1 ∧ lowDyadicScale I.T ≤ d i.2.2) ∧
          cutoffLastIsLow i := by
      dsimp only [n] at ha
      have h₁ : i.1.1.1 < 2 * (a + 1) + 1 := by omega
      have h₂ : i.1.1.2 < a + 1 + 1 := by omega
      have h₃ : i.2.1 < a + 1 + 1 := by omega
      have h₄ : i.2.2 < a + 1 + 1 := by omega
      constructor
      · intro hi
        obtain ⟨hcap, hlow⟩ := Finset.mem_filter.1 hi
        have hp := Finset.mem_product.1 (Finset.mem_product.1 hcap).2
        exact ⟨⟨(Finset.mem_filter.1 hp.1).2, (Finset.mem_filter.1 hp.2).2⟩, hlow⟩
      · rintro ⟨⟨hp, hq⟩, hlow⟩
        refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, Finset.mem_product.2 ⟨?_, ?_⟩⟩,
          hlow⟩
        · exact Finset.mem_preimage.2
            (Finset.mem_product.2 ⟨Finset.mem_range.2 h₁, Finset.mem_range.2 h₂⟩)
        · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 h₃, hp⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 h₄, hq⟩
    refine ⟨(hMem m hm).trans (hMem n le_rfl).symm, ?_⟩
    have hN₀ : max i.1.1.2 (max i.2.1 i.2.2) + 3 ≤ n := Nat.add_le_add_right hLMN _
    have he := cutoffLastContractedBand_eq_of_plateau I ϰ hχ hI.2.2.2.1 Q k l i
      (hN₀.trans hm) hN₀ ω
    funext z
    exact congrFun (congrFun he z.1) z.2
  have hLim := last_tendsto_pointwise_sum s F lastBandWeight
    ((hWeight I.T).trans_lt ofReal_lt_top).ne (ENNReal.mul_ne_top ofReal_ne_top hU.ne)
    hD hPlateau
  apply hLim.congr
  intro mm
  apply le_antisymm
  · refine iSup_le fun z => le_iSup_of_le (z.1 : ℝ) (le_iSup_of_le z.1.2 ?_)
    exact le_iSup (fun x : Torus2 => ‖cutoffLastLowSum I ϰ Q k l ω mm.1 z.1 x -
      cutoffLastLowSum I ϰ Q k l ω mm.2 z.1 x‖ₑ) z.2
  · refine iSup_le fun t => iSup_le fun ht => iSup_le fun x => ?_
    exact le_iSup (fun z : D =>
      ‖(∑ i ∈ s mm.1, F mm.1 i z) - ∑ i ∈ s mm.2, F mm.2 i z‖ₑ) (⟨t, ht⟩, x)

private theorem last_timeNorm_le_of_uniform {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T θ : ℝ}
    (hT₁ : T ≤ 1) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (r : ℝ≥0∞)
    {f : ℝ → Torus2 → E} (hf : StronglyMeasurable (Function.uncurry f))
    {D : ℝ≥0∞} (hD : D < ⊤) (hb : ∀ t ∈ Ioc 0 T, ∀ x, ‖f t x‖ₑ ≤ D) :
    timeRegLrENorm T (-θ) r f ≤ 2 * ((volume : Measure Torus2) univ ^ r.toReal⁻¹) * D := by
  let μ := (volume : Measure ℝ).restrict (Icc 0 T)
  let ν : Measure Torus2 := volume
  let q := 1 / θ
  let N (t : ℝ) := eLpNorm (f t) ⊤ ν
  have hq : 1 ≤ q := (le_div_iff₀ hθ).2 (by simpa using hθ₁)
  have hqa : 1 / q ≤ -(-θ) := by simp [q]
  have hμ : μ univ ≤ 1 := by
    simp [μ, Real.volume_Icc, ofReal_le_one.2 hT₁]
  have hB (t : ℝ) (ht : t ∈ Ioc 0 T) : N t ≤ D := by
    rw [show N t = eLpNorm (f t) ⊤ ν from rfl, eLpNorm_exponent_top]
    · exact eLpNormEssSup_le_of_ae_enorm_bound (ae_of_all _ (hb t ht))
    · exact (hf.comp_measurable measurable_prodMk_left).aestronglyMeasurable
  have hN : eLpNorm N (ofReal q) μ ≤ D := by
    have hm : AEStronglyMeasurable N μ := para_spatialNorm_aesm hf.aestronglyMeasurable
    have hDom : ∀ᵐ t ∂μ, ‖N t‖ₑ ≤ D := by
      rw [show μ = (volume : Measure ℝ).restrict (Ioc 0 T) from restrict_Ioc_eq_restrict_Icc.symm]
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      simpa only [enorm_eq_self] using hB t ht
    refine (eLpNorm_le_of_ae_enorm_bound hm hDom).trans ?_
    change D * μ univ ^ (ofReal q).toReal⁻¹ ≤ D
    exact mul_le_of_le_one_right' (ENNReal.rpow_le_one hμ (inv_nonneg.mpr toReal_nonneg))
  have h := timeRegLrENorm_le_cutoffVariance_mixedNorm hT₁ hq (neg_neg_of_pos hθ) hqa r
    hf.aestronglyMeasurable (hN.trans_lt hD)
  calc
    _ ≤ 2 * (D * ν univ ^ r.toReal⁻¹) := by
      refine h.trans ?_
      gcongr
    _ = _ := by ac_rfl

private theorem last_intervalIntegrable_of_bound {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} (hT : 0 ≤ T) {f : ℝ → E} (hf : StronglyMeasurable f) {D : ℝ≥0∞}
    (hD : D < ⊤) (hb : ∀ t ∈ Ioc 0 T, ‖f t‖ₑ ≤ D) : IntervalIntegrable f volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  apply Measure.integrableOn_of_bounded (M := D.toReal)
    (by rw [Real.volume_Ioc]; exact ofReal_ne_top) hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
  exact_mod_cast (ENNReal.toReal_mono hD.ne (hb t ht))

/-- Internal. The summed low part has all three control clauses with the first-chaos
moment exponent. The uniform spatial and time bound is used only on positive times. -/
theorem cutoffLastLowSum_control (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (hQ : IsYEquivariant S Q) :
    UniformBound S χ (fun I ϰ C =>
      ∀ k l : Fin 2, Control I.P (cutoffLastLowSum I ϰ Q k l)
        (timeNorm I ϰ (-thetaOf ϰ)) 1 (rawScale I.T ϰ C 3)) := by
  classical
  have hb := cutoffLastLowSum_pointwise_bound S hχ Q hQ
  have hc := cutoffLastLowSum_uniform_cauchy S hχ Q hQ
  have hm := cutoffLinearModSolNorm_control S hχ
  have hJ := eventually_exists_joint_cutoffLastContractedBand S hχ Q
  unfold UniformBound at hb hc hm ⊢
  filter_upwards [hb, hc, hm, hJ] with C₀ hb hc hm hJ
  have hsmall : ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), ϰ ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with ϰ h₀ h₁
    exact ⟨h₀, h₁⟩
  filter_upwards [hb, hc, hm, hJ, hsmall] with ϰ hb hc hm hJ hϰ
  have hϰ₀ : 0 < ϰ := hϰ.1
  have hθ : 0 < thetaOf ϰ := pow_pos hϰ₀ _
  have hθ₁ : thetaOf ϰ < 1 := pow_lt_one₀ hϰ₀.le hϰ.2 (by decide)
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ₀ _
  have hκ₁ : kappaOf ϰ < 1 := pow_lt_one₀ hϰ₀.le hϰ.2 (by decide)
  let r := ofReal (rOf ϰ)
  have hr : 1 ≤ r := ENNReal.one_le_ofReal.2 (one_le_rOf hϰ₀ hϰ.2.le)
  let D := 2 * ((volume : Measure Torus2) univ ^ r.toReal⁻¹)
  have hD : D < ⊤ := ENNReal.mul_lt_top (by norm_num) <|
    ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr toReal_nonneg) (measure_ne_top _ _)
  let A := D.toReal + 1
  have hA : 0 < A := by dsimp only [A]; positivity
  have hDA : D ≤ ofReal A := by
    rw [← ofReal_toReal hD.ne]
    exact ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
  obtain ⟨T₁, hT₁, B, hB, hb⟩ := hb
  obtain ⟨T₂, hT₂, _, _, hc⟩ := hc
  obtain ⟨T₃, hT₃, C, hC, hm⟩ := hm
  let T₀ := min T₁ (min T₂ T₃)
  have hT₀ : T₀ ∈ Ioc 0 (1 / 128 : ℝ) :=
    ⟨lt_min hT₁.1 (lt_min hT₂.1 hT₃.1), (min_le_left _ _).trans hT₁.2⟩
  refine ⟨T₀, hT₀, A * B * C, by positivity, ?_⟩
  intro Ω _ I hI k l
  let : IsProbabilityMeasure I.P := hI.1
  let : MeasurableSpace Y₂ := borel _
  let : BorelSpace Y₂ := ⟨rfl⟩
  let Z := ℝ × Torus2
  let X (m : ℕ) (ω : Ω) := cutoffLastLowSum I ϰ Q k l ω m
  let N := timeNorm (F := Y₂) I ϰ (-thetaOf ϰ)
  let U (ω : Ω) := ⨆ m, modSolNorm (yAct S) I.B ϰ I.T (-kappaOf ϰ)
    ((I.D ϰ ω m).ansatz.linear)
  let s (m : ℕ) := (cutoffLastBandIndices I.T ϰ m).filter cutoffLastIsLow
  have hT := hI.2.2.1.1
  have hT' := hI.2.2.1.2.trans (hT₀.2.trans (by norm_num : (1 / 128 : ℝ) ≤ 1))
  have hB₁ : ∀ᵐ ω ∂I.P, ∀ m t, t ∈ Ioc 0 I.T → ∀ x,
      ‖X m ω t x‖ₑ ≤ ofReal (rawScale I.T ϰ B 2) * U ω :=
    hb I (last_admissible_mono I hI (min_le_left _ _)) k l
  have hC₁ := hc I (last_admissible_mono I hI ((min_le_left T₂ T₃).trans'
    (min_le_right T₁ (min T₂ T₃)))) k l
  have hMom : Moment I.P U 1 (rawScale I.T ϰ C 1) :=
    (hm I (last_admissible_mono I hI
      ((min_le_right _ _).trans (min_le_right _ _)))).1
  have hFin : ∀ᵐ ω ∂I.P, U ω < ⊤ := by
    have h := last_square_of_moment (A := rawScale I.T ϰ C 1)
      (by unfold rawScale; exact mul_nonneg hC.le (Real.rpow_nonneg hT.le _)) hMom
    have hm : AEMeasurable (fun ω => U ω ^ (2 : ℕ)) I.P := hMom.1.pow_const _
    filter_upwards [ae_lt_top' hm (h.trans_lt ofReal_lt_top).ne] with ω hω
    exact lt_top_iff_ne_top.2 fun he => by simp [he] at hω
  choose G hG hGe using fun m i => hJ I hT₀.2 hκ hκ₁ hI k l m i
  let F (m : ℕ) (z : Z × Ω) := ∑ i ∈ s m, G m i z
  have hFm (m : ℕ) : StronglyMeasurable (F m) :=
    (s m).stronglyMeasurable_fun_sum fun i _ => hG m i
  have hFe : ∀ᵐ ω ∂I.P, ∀ m (z : Z), z.1 ∈ Ioc 0 I.T → F m (z, ω) = X m ω z.1 z.2 := by
    filter_upwards [ae_all_iff.2 fun m => ae_all_iff.2 (hGe m)] with ω hω m z hz
    exact Finset.sum_congr rfl fun i _ => hω m i z hz
  have hPath (m : ℕ) (ω : Ω) : StronglyMeasurable (fun z : Z => F m (z, ω)) :=
    (hFm m).comp_measurable measurable_prodMk_right
  have hf₁ : ∀ᵐ ω ∂I.P, ∀ m, N (X m ω) ≤
      (ofReal A * ofReal (rawScale I.T ϰ B 2)) * U ω := by
    filter_upwards [hFe, hFin, hB₁] with ω hω hU hBound m
    change timeRegLrENorm I.T (-thetaOf ϰ) r (X m ω) ≤ _
    rw [timeRegLrENorm_congr_of_neg r (neg_neg_of_pos hθ)
      (f := X m ω) (g := fun t x => F m ((t, x), ω))
      (fun t ht => funext fun x => (hω m (t, x) ht).symm)]
    have h := last_timeNorm_le_of_uniform hT' hθ hθ₁.le r
      (f := fun t x => F m ((t, x), ω)) (hPath m ω)
      (ENNReal.mul_lt_top ofReal_lt_top hU) (fun t ht x => by
        rw [hω m (t, x) ht]
        exact hBound m t ht x)
    refine h.trans ?_
    rw [mul_assoc (ofReal A)]
    exact mul_le_mul_of_nonneg_right hDA bot_le
  have hMeas (m : ℕ) : AEMeasurable (fun ω => N (X m ω)) I.P := by
    have hint (x : Torus2) : ∀ᵐ ω ∂I.P,
        IntervalIntegrable (fun t => F m ((t, x), ω)) volume 0 I.T := by
      filter_upwards [hFe, hFin, hB₁] with ω hω hU hBound
      exact last_intervalIntegrable_of_bound hT.le
        ((hPath m ω).comp_measurable (measurable_id.prodMk measurable_const))
        (ENNReal.mul_lt_top ofReal_lt_top hU)
        (fun t ht => (congrArg enorm (hω m (t, x) ht)).le.trans (hBound m t ht x))
    refine (aestronglyMeasurable_timeRegLrENorm_of_joint hT hT'
      (by linarith : -1 < -thetaOf ϰ) (neg_neg_of_pos hθ) hr ofReal_ne_top
      (hFm m).measurable hint).aemeasurable.congr ?_
    exact hFe.mono fun ω hω => timeRegLrENorm_congr_of_neg _ (neg_neg_of_pos hθ)
      fun t ht => funext fun x => hω m (t, x) ht
  have hSup := AEMeasurable.iSup hMeas
  refine ⟨⟨hSup, fun p hp => ?_⟩, hMeas, ?_⟩
  · calc
      _ ≤ eLpNorm (fun ω => (ofReal A * ofReal (rawScale I.T ϰ B 2)) * U ω) (ofReal p) I.P :=
        eLpNorm_mono_enorm_ae hSup.aestronglyMeasurable
          (hf₁.mono fun ω hω => by simpa only [enorm_eq_self] using iSup_le hω)
      _ ≤ (ofReal A * ofReal (rawScale I.T ϰ B 2)) *
          ofReal (rawScale I.T ϰ C 1 * p ^ (1 / 2 : ℝ)) := by
        rw [eLpNorm_const_mul_ennreal hMom.1.aestronglyMeasurable]
        exact mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_one] using hMom.2 p hp) bot_le
      _ = _ := by
        rw [← ofReal_mul hA.le, ← ofReal_mul (by unfold rawScale; positivity)]
        congr 1
        simp only [rawScale, Nat.cast_one, Nat.cast_ofNat, one_mul]
        rw [show -((2 : ℝ) * lambda1Of ϰ / 2) = -lambda1Of ϰ by ring,
          show -((3 : ℝ) * lambda1Of ϰ / 2) =
            -lambda1Of ϰ + -(lambda1Of ϰ / 2) by ring, Real.rpow_add hT]
        ring
  · filter_upwards [hFe, hFin, hB₁, hC₁] with ω hω hU hBound hCauchy
    let J (mm : ℕ × ℕ) := ⨆ t ∈ Ioc 0 I.T, ⨆ x : Torus2,
      ‖X mm.1 ω t x - X mm.2 ω t x‖ₑ
    have hLim : Tendsto (fun mm => D * J mm) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul
        (show Tendsto J atTop (𝓝 0) from hCauchy) (Or.inr hD.ne)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim (fun _ => zero_le)
    intro mm
    have hJlt : J mm < ⊤ := by
      let C₀ := ofReal (rawScale I.T ϰ B 2) * U ω
      have hJle : J mm ≤ C₀ + C₀ := by
        refine iSup_le fun t => iSup_le fun ht => iSup_le fun x => ?_
        exact enorm_sub_le.trans (add_le_add (hBound _ t ht x) (hBound _ t ht x))
      have hC₀ : C₀ < ⊤ := ENNReal.mul_lt_top ofReal_lt_top hU
      exact hJle.trans_lt (ENNReal.add_lt_top.2 ⟨hC₀, hC₀⟩)
    have he : ∀ t ∈ Ioc 0 I.T, (X mm.1 ω - X mm.2 ω) t =
        (fun x => F mm.1 ((t, x), ω) - F mm.2 ((t, x), ω)) := by
      intro t ht
      funext x
      simp only [Pi.sub_apply, hω mm.1 (t, x) ht, hω mm.2 (t, x) ht]
    change timeRegLrENorm I.T (-thetaOf ϰ) r (X mm.1 ω - X mm.2 ω) ≤ D * J mm
    rw [timeRegLrENorm_congr_of_neg r (neg_neg_of_pos hθ) he]
    apply last_timeNorm_le_of_uniform hT' hθ hθ₁.le r
      (f := fun t x => F mm.1 ((t, x), ω) - F mm.2 ((t, x), ω))
      ((hPath mm.1 ω).sub (hPath mm.2 ω)) hJlt
    intro t ht x
    rw [hω mm.1 (t, x) ht, hω mm.2 (t, x) ht]
    exact le_iSup_of_le t (le_iSup_of_le ht
      (le_iSup (fun y => ‖X mm.1 ω t y - X mm.2 ω t y‖ₑ) x))

end YangMillsGlobal.Proofs.CutoffEnhancement

end
