/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Initial.IsYMFlowFrom
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Local.ModSolNorm
public import YangMillsGlobal.Frozen.Local.NlNorm
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Local.SolNorm
public import YangMillsGlobal.Frozen.Local.YAct
public import YangMillsGlobal.Frozen.Local.YKernel
public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.Params.Lambda1Of
public import YangMillsGlobal.Frozen.Params.LambdaOf
public import YangMillsGlobal.Frozen.Params.Reg1Of
public import YangMillsGlobal.Frozen.Params.Reg2Of
import YangMillsGlobal.Frozen.Section7.WeightedCovariantSchauderOne
import YangMillsGlobal.Frozen.Section7.WeightedCovariantSchauderTwo
import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.LocalTheory.FixedPoint
import YangMillsGlobal.LocalTheory.NonlinearCounterterm
import YangMillsGlobal.LocalTheory.ParacontrolledEstimate
import YangMillsGlobal.LocalTheory.ProductEstimateInputs
import YangMillsGlobal.LocalTheory.SolutionNormSeries
import YangMillsGlobal.LocalTheory.TemporalProduct
import Mathlib.Tactic.Ring

/-!
# Nonlinear power remainder estimates

The polarised mixed and cubic bounds for `local:lem-nl-power` and the subtraction of the
deterministic cubic in `local:rem-nl-power` (`Yang-Mills_Global.tex` L9904–9929, L9968–9987).
The mixed bound uses the temporal product estimate, and the cubic bound uses weighted
pointwise reconstruction. The three polarised cubic differences each contain a pure
remainder factor.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology TensorProduct

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₂" => Y ⊗[ℝ] Y
local notation "d" => (fun j : ℕ => (2 : ℝ) ^ j)
local notation "tp[" T ", " a "]" => ENNReal.ofReal ((T : ℝ) ^ (a : ℝ))

private theorem powerRemainder_time_mul {T : ℝ} (hT : 0 < T) (a b : ℝ) :
    tp[T, a] * tp[T, b] = tp[T, a + b] := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _), ← Real.rpow_add hT]

private theorem powerRemainder_param_pow {ϰ : ℝ} (hϰ : ϰ ∈ Ioo (0 : ℝ) (1 / 8))
    {m : ℕ} (hm : 4 ≤ m) : ϰ ^ m ≤ ϰ ^ (2 : ℕ) / 64 := calc
  ϰ ^ m ≤ ϰ ^ (4 : ℕ) := pow_le_pow_of_le_one hϰ.1.le
    (hϰ.2.le.trans (by norm_num)) hm
  _ = ϰ ^ 2 * ϰ ^ 2 := by ring
  _ ≤ ϰ ^ 2 * (1 / 8 : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hϰ.1.le hϰ.2.le _) (by positivity)
  _ = _ := by ring

private theorem powerRemainder_finite_factors {L C X A B : ℝ≥0∞} (hC : C ≠ 0)
    (hzero : X = 0 ∨ A = 0 ∨ B = 0 → L = 0)
    (hfinite : X < ⊤ → A < ⊤ → B < ⊤ → L ≤ C * X * A * B) :
    L ≤ C * X * A * B := by
  by_cases h : X = 0 ∨ A = 0 ∨ B = 0
  · exact (hzero h).trans_le bot_le
  push Not at h
  by_cases hx : X = ⊤
  · simp [hx, ENNReal.mul_top hC, ENNReal.top_mul, h.2.1, h.2.2]
  by_cases ha : A = ⊤
  · simp [ha, ENNReal.mul_top (mul_ne_zero hC h.1), ENNReal.top_mul, h.2.2]
  by_cases hb : B = ⊤
  · simp [hb, ENNReal.mul_top (mul_ne_zero (mul_ne_zero hC h.1) h.2.1)]
  exact hfinite (lt_top_iff_ne_top.mpr hx) (lt_top_iff_ne_top.mpr ha) (lt_top_iff_ne_top.mpr hb)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem powerRemainder_nl_congr
    {act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {χ : ℝ → ℝ} {T α ν : ℝ}
    {f g : ℝ → Torus2 → Y} (h : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, f t x = g t x) :
    nlNorm act B K χ T α ν f = nlNorm act B K χ T α ν g := by
  have hae : Function.uncurry f =ᵐ[schauderCylinder T] Function.uncurry g := by
    rw [schauderCylinder, Measure.restrict_prod_eq_prod_univ]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with z hz
    exact h z.1 hz.1 z.2
  unfold nlNorm
  simp_rw [nlBlockNorm_congr_ae_cylinder act B K χ α ν _ hae]

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem powerRemainder_nl_zero
    {act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {χ : ℝ → ℝ} {T α ν : ℝ}
    {f : ℝ → Torus2 → Y} (h : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, f t x = 0) :
    nlNorm act B K χ T α ν f = 0 := by
  rw [powerRemainder_nl_congr (g := 0) h]
  apply le_antisymm _ bot_le
  exact (nlNorm_le_iff K χ α ν 0).mpr fun j _ => (nlBlockNorm_zero K χ α ν (d j)).le

private theorem powerRemainder_rescale {T α s δ C : ℝ} {j : ℕ} {X Λ R : ℝ≥0∞}
    (hT : 0 < T) (hTmax : T ≤ 1 / 128) (hj : lowDyadicScale T ≤ d j)
    (hb : 0 ≤ -(α + s)) (hΛ : Λ ≤ tp[T, -δ])
    (h : tp[d j, -α] * X ≤ ENNReal.ofReal C * Λ * tp[d j, s] * R) :
    X ≤ ENNReal.ofReal C * tp[128, -(α + s) / 2] * tp[T, -(α + s) / 2 - δ] * R := by
  have hd : 0 < d j := by positivity
  have hcancel : tp[d j, α] * tp[d j, -α] = 1 := by
    rw [powerRemainder_time_mul hd, add_neg_cancel]
    simp [Real.rpow_zero]
  have hscale := rpow_neg_le_of_isGreatest_lowScale_le hT
    (isGreatest_lowDyadicScale hT hTmax) hb hj
  rw [neg_neg, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 128) hT.le] at hscale
  have hscale' : tp[d j, α + s] * Λ ≤ tp[128, -(α + s) / 2] * tp[T, -(α + s) / 2 - δ] := by
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hscale) hΛ).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), mul_assoc, powerRemainder_time_mul hT, sub_eq_add_neg]
  calc
    X = tp[d j, α] * (tp[d j, -α] * X) := by rw [← mul_assoc, hcancel, one_mul]
    _ ≤ tp[d j, α] * (ENNReal.ofReal C * Λ * tp[d j, s] * R) := mul_le_mul_right h _
    _ = ENNReal.ofReal C * (tp[d j, α + s] * Λ) * R := by
      rw [← powerRemainder_time_mul hd]
      ac_rfl
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_left (mul_le_mul_right hscale' (ENNReal.ofReal C)) R

private theorem powerRemainder_max_scale {T e : ℝ} {j : ℕ}
    (hT : 0 < T) (hTmax : T ≤ 1 / 128) (hj : lowDyadicScale T ≤ d j) (he : 0 ≤ e) :
    max (d j ^ e) (lowDyadicScale T ^ e) = d j ^ e := by
  obtain ⟨l, hl⟩ := exists_lowDyadicScale_eq_two_pow hT hTmax
  have hp : 0 ≤ lowDyadicScale T := by rw [hl]; positivity
  exact max_eq_left (Real.rpow_le_rpow hp hj he)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem powerRemainder_reconstruct_zero
    {act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y} {B : ℝ → Torus2 → OneFormVal 𝔤} {T α η : ℝ}
    {W : ℕ → ℝ → Torus2 → Y} (h : solNorm act B T α η W = 0)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
    xStructureReconstruct T W t x = 0 := by
  unfold xStructureReconstruct
  have hz (j : {j : ℕ // lowDyadicScale T ≤ d j}) : W j t x = 0 :=
    congrFun (eq_zero_of_solNorm_eq_zero h j.property t ht) x
  simp only [hz, tsum_zero]

omit [FiniteDimensional ℝ V] in
private theorem powerRemainder_capped
    {act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y} {B : ℝ → Torus2 → OneFormVal 𝔤} {T ϰ : ℝ}
    {U : ℕ → ℝ → Torus2 → Y} (J : ℕ) (hU : modSolNorm act B ϰ T (-kappaOf ϰ) U < ⊤) :
    let cap := (Finset.range (J + 1)).filter fun j => lowDyadicScale T ≤ d j
    let g : ℝ → Torus2 → Y := fun t x => ∑ j ∈ cap, U j t x
    ContinuousOn (Function.uncurry g) (Ioc (0 : ℝ) T ×ˢ univ) ∧
      ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, ‖g t x‖ ≤
        (∑ j ∈ cap, d j ^ kappaOf ϰ) * (modSolNorm act B ϰ T (-kappaOf ϰ) U).toReal := by
  classical
  intro cap g
  have hb (j : ℕ) (hj : j ∈ cap) :
      modSolBlockNorm act B ϰ T (-kappaOf ϰ) (d j) (U j) ≤
        modSolNorm act B ϰ T (-kappaOf ϰ) U :=
    (modSolNorm_le_iff ϰ (-kappaOf ϰ) U).mp le_rfl j (Finset.mem_filter.mp hj).2
  constructor
  · apply continuousOn_finsetSum
    intro j hj
    have hs : solBlockNorm act B T (-kappaOf ϰ) 0 (d j) (U j) < ⊤ :=
      (le_self_add.trans (hb j hj)).trans_lt hU
    exact ((isParabolicC10On_of_solBlockNorm_ne_top hs.ne) [] (by decide)).1
  · intro t ht x
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have h := enorm_word_le_modSolBlockNorm (act := act) (B := B)
      (f := U j) (w := []) (ϰ := ϰ) (α := -kappaOf ϰ)
      (show 0 < d j by positivity) (by decide) ht x
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hU.ne)
      (h.trans (mul_le_mul_right (hb j hj) _))
    simpa only [spaceTimeDerivativeWord, show parabolicOrder [] = 0 from rfl,
      Nat.cast_zero, add_zero, neg_neg, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity : 0 ≤ d j) _), toReal_enorm] using h'

private theorem powerRemainder_reconstruct_add
    {act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {T α β η : ℝ} {Wd Wr : ℕ → ℝ → Torus2 → Y}
    (hT : 0 < T) (hTmax : T ≤ 1 / 128) (hα : 0 < α) (hβ : 0 < β)
    (hd : solNorm act B T α η Wd < ⊤) (hr : solNorm act B T β η Wr < ⊤)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
    xStructureReconstruct T (Wd + Wr) t x =
      xStructureReconstruct T Wd t x + xStructureReconstruct T Wr t x := by
  exact (xStructure_weighted_reconstruction_summable act hT hTmax hα Wd hd ht x).of_norm.tsum_add
    (xStructure_weighted_reconstruction_summable act hT hTmax hβ Wr hr ht x).of_norm

private theorem powerRemainder_reconstruct_aestronglyMeasurable
    {act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y} {B : ℝ → Torus2 → OneFormVal 𝔤} {T α η : ℝ}
    {W : ℕ → ℝ → Torus2 → Y} (hW : solNorm act B T α η W < ⊤) :
    AEStronglyMeasurable (Function.uncurry (xStructureReconstruct T W)) (schauderCylinder T) := by
  let noiseMeasurableSpace : MeasurableSpace Y := borel Y
  let noiseBorelSpace : BorelSpace Y := ⟨rfl⟩
  apply AEMeasurable.aestronglyMeasurable
  apply AEMeasurable.tsum
  intro j
  have hb := ((solNorm_le_iff α η W).mp le_rfl j.1 j.2).trans_lt hW
  have hc := ((isParabolicC10On_of_solBlockNorm_ne_top hb.ne) [] (by decide)).1
  rw [schauderCylinder, Measure.restrict_prod_eq_prod_univ]
  exact (hc.aestronglyMeasurable (measurableSet_Ioc.prod MeasurableSet.univ)).aemeasurable

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem powerRemainder_tmul3_weight
    (L : Y₂ ⊗[ℝ] Y →ₗ[ℝ] Y) {t : ℝ} (ht : 0 < t) (a b c : ℝ) (u v w : Y) :
    t ^ (a + b + c) • L ((u ⊗ₜ[ℝ] v) ⊗ₜ[ℝ] w) =
      L (((t ^ a • u) ⊗ₜ[ℝ] (t ^ b • v)) ⊗ₜ[ℝ] (t ^ c • w)) := by
  simp only [TensorProduct.smul_tmul_smul, map_smul]
  rw [Real.rpow_add ht, Real.rpow_add ht]

private theorem powerRemainder_point_le {E : Type*} [NormedAddCommGroup E]
    {f : Torus2 → E} (hf : Continuous f) {M : ℝ≥0∞} (hM : eLpNorm f ⊤ volume ≤ M)
    (x : Torus2) : ‖f x‖ₑ ≤ M := by
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable] at hM
  have hae : ∀ᵐ x ∂volume, ‖f x‖ₑ ≤ M :=
    (enorm_ae_le_eLpNormEssSup f volume).mono fun _ hx => hx.trans hM
  have hd := Measure.dense_of_ae hae
  exact (isClosed_le hf.enorm continuous_const).closure_subset_iff.mpr Subset.rfl
    (hd.closure_eq ▸ mem_univ x)

private theorem powerRemainder_holder_points {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T b : ℝ} {f : ℝ → Torus2 → E} {A : ℝ≥0∞} (hb : 0 < b)
    (hf : ContinuousOn (Function.uncurry f) (Icc (0 : ℝ) T ×ˢ univ))
    (hA : timeRegLrENorm T b ⊤ f ≤ A) :
    (∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖f t x‖ₑ ≤ A) ∧
      (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Ioc s T, ∀ x,
        ‖f t x - f s x‖ₑ ≤ A * tp[t - s, b]) := by
  have hc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : Continuous (f t) :=
    continuousOn_univ.mp (hf.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ => ⟨ht, mem_univ x⟩))
  simp only [timeRegLrENorm, hb.not_gt, hb.ne', ite_false, timeHolderLrENorm] at hA
  constructor
  · intro t ht x
    exact powerRemainder_point_le (hc t ht)
      ((le_iSup₂_of_le t ht le_rfl).trans (le_self_add.trans hA)) x
  · intro s hs t ht x
    apply powerRemainder_point_le ((hc t ⟨hs.1.trans ht.1.le, ht.2⟩).sub (hc s hs)) _ x
    apply (ENNReal.div_le_iff_le_mul (Or.inl
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (sub_pos.mpr ht.1) b)).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mp
    let R (u v : ℝ) := eLpNorm (f v - f u) ⊤ volume / tp[v - u, b]
    exact (le_iSup₂_of_le (f := fun u _ => ⨆ v ∈ Ioc u T, R u v) s hs
      (le_iSup₂_of_le (f := fun v _ => R s v) t ht le_rfl)).trans (le_add_self.trans hA)

private theorem powerRemainder_holder_tmul {T b : ℝ} {f g : ℝ → Torus2 → Y}
    {A B : ℝ≥0∞} (hb : 0 < b)
    (hf : ContinuousOn (Function.uncurry f) (Icc (0 : ℝ) T ×ˢ univ))
    (hg : ContinuousOn (Function.uncurry g) (Icc (0 : ℝ) T ×ˢ univ))
    (hA : timeRegLrENorm T b ⊤ f ≤ A) (hB : timeRegLrENorm T b ⊤ g ≤ B) :
    timeRegLrENorm T b ⊤ (fun t x => f t x ⊗ₜ[ℝ] g t x) ≤ 3 * A * B := by
  obtain ⟨hfs, hfi⟩ := powerRemainder_holder_points hb hf hA
  obtain ⟨hgs, hgi⟩ := powerRemainder_holder_points hb hg hB
  let F (t : ℝ) (x : Torus2) := f t x ⊗ₜ[ℝ] g t x
  have hF : ContinuousOn (Function.uncurry F) (Icc (0 : ℝ) T ×ˢ univ) :=
    TensorProduct.continuous_tmul.comp_continuousOn (hf.prodMk hg)
  have hc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : Continuous (F t) :=
    continuousOn_univ.mp (hF.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ => ⟨ht, mem_univ x⟩))
  have hLp {p : Torus2 → Y₂} (hp : Continuous p) {M : ℝ≥0∞} (hM : ∀ x, ‖p x‖ₑ ≤ M) :
      eLpNorm p ⊤ volume ≤ M := by
    rw [eLpNorm_exponent_top hp.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_enorm_bound (Eventually.of_forall hM)
  change timeRegLrENorm T b ⊤ F ≤ _
  simp only [timeRegLrENorm, hb.not_gt, hb.ne', ite_false, timeHolderLrENorm]
  calc
    _ ≤ (A * B) + (A * B + A * B) := by
      apply add_le_add
      · refine iSup₂_le fun t ht => hLp (hc t ht) fun x => ?_
        simpa only [F, TensorProduct.enorm_tmul] using mul_le_mul' (hfs t ht x) (hgs t ht x)
      · refine iSup₂_le fun s hs => iSup₂_le fun t ht => ?_
        apply (ENNReal.div_le_iff_le_mul (Or.inl
          (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (sub_pos.mpr ht.1) b)).ne')
          (Or.inl ENNReal.ofReal_ne_top)).mpr
        have ht' : t ∈ Icc (0 : ℝ) T := ⟨hs.1.trans ht.1.le, ht.2⟩
        refine hLp ((hc t ht').sub (hc s hs)) fun x => ?_
        change ‖F t x - F s x‖ₑ ≤ _
        have hdif : F t x - F s x = (f t x - f s x) ⊗ₜ[ℝ] g t x +
            f s x ⊗ₜ[ℝ] (g t x - g s x) := by
          dsimp [F]
          rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub]
          abel
        rw [hdif, add_mul]
        refine (enorm_add_le ((f t x - f s x) ⊗ₜ[ℝ] g t x)
          (f s x ⊗ₜ[ℝ] (g t x - g s x))).trans (add_le_add ?_ ?_)
        · rw [TensorProduct.enorm_tmul, mul_right_comm A]
          exact mul_le_mul' (hfi s hs t ht x) (hgs t ht' x)
        · rw [TensorProduct.enorm_tmul, mul_assoc]
          exact mul_le_mul' (hfs s hs x) (hgi s hs t ht x)
    _ = _ := by ring

private theorem powerRemainder_sum_bound {T a l Cd Cr : ℝ}
    (hT : 0 < T) (hT₁ : T ≤ 1) (ha : -l ≤ a) {D R : ℝ≥0∞} :
    ENNReal.ofReal Cd * tp[T, a] * D + ENNReal.ofReal Cr * tp[T, 1 / 2 - l] * R ≤
      ENNReal.ofReal (max Cd Cr) * tp[T, -l] * (D + tp[T, 1 / 2] * R) := by
  rw [mul_add]
  apply add_le_add
  · exact mul_le_mul_left (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hT hT₁ ha))) _
  · rw [← mul_assoc, mul_assoc (ENNReal.ofReal (max Cd Cr)), powerRemainder_time_mul hT]
    rw [show -l + 1 / 2 = 1 / 2 - l by ring]
    gcongr
    exact le_max_right _ _

private theorem powerRemainder_close {T a b q C D : ℝ} {F R X Z₁ Z₂ : ℝ≥0∞}
    (hT : 0 < T) (hT₁ : T ≤ 1) (hq : q ≤ a + b) (hC : 0 ≤ C)
    (hF : F ≤ ENNReal.ofReal C * tp[T, a] * R)
    (hR : R ≤ ENNReal.ofReal D * tp[T, b] * X * Z₁ * Z₂) :
    F ≤ ENNReal.ofReal (C * D) * tp[T, q] * X * Z₁ * Z₂ := by
  calc
    F ≤ ENNReal.ofReal C * tp[T, a] * (ENNReal.ofReal D * tp[T, b] * X * Z₁ * Z₂) :=
      hF.trans (mul_le_mul_right hR _)
    _ = ENNReal.ofReal (C * D) * tp[T, a + b] * X * Z₁ * Z₂ := by
      rw [ENNReal.ofReal_mul hC, ← powerRemainder_time_mul hT]
      ac_rfl
    _ ≤ _ := by
      have ht := ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hT hT₁ hq)
      exact mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl ht) le_rfl) le_rfl) le_rfl

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem powerRemainder_nl_rescale
    {act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {χ : ℝ → ℝ}
    {T α ν s δ C : ℝ} {f : ℝ → Torus2 → Y} {Λ R : ℝ≥0∞}
    (hT : 0 < T) (hTmax : T ≤ 1 / 128) (hb : 0 ≤ -(α + s)) (hC : 0 ≤ C)
    (hΛ : Λ ≤ tp[T, -δ])
    (h : ∀ j : ℕ, lowDyadicScale T ≤ d j →
      tp[d j, -α] * nlBlockNorm act B K χ T α ν (d j) f ≤
        ENNReal.ofReal C * Λ * tp[d j, s] * R) :
    nlNorm act B K χ T α ν f ≤
      ENNReal.ofReal (C * (128 : ℝ) ^ (-(α + s) / 2)) * tp[T, -(α + s) / 2 - δ] * R := by
  apply (nlNorm_le_iff K χ α ν f).mpr
  intro j hj
  rw [ENNReal.ofReal_mul hC]
  exact powerRemainder_rescale hT hTmax hj hb hΛ (h j hj)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem powerRemainder_pair_zero
    {act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {T α β η : ℝ} {Wd Wr : ℕ → ℝ → Torus2 → Y}
    (hT : 0 < T)
    (h : solNorm act B T α η Wd + tp[T, 1 / 2] * solNorm act B T β η Wr = 0)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
    xStructureReconstruct T (Wd + Wr) t x = 0 := by
  have ⟨hd, hr⟩ := add_eq_zero.mp h
  have hz := (mul_eq_zero.mp hr).resolve_left
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hT _)).ne'
  unfold xStructureReconstruct
  have he (j : {j : ℕ // lowDyadicScale T ≤ d j}) : (Wd + Wr) j t x = 0 := by
    change Wd j t x + Wr j t x = 0
    rw [congrFun (eq_zero_of_solNorm_eq_zero hd j.2 t ht) x,
      congrFun (eq_zero_of_solNorm_eq_zero hz j.2 t ht) x]
    simp
  simp only [he, tsum_zero]

private theorem powerRemainder_pair_finite {T : ℝ} {D R : ℝ≥0∞} (hT : 0 < T)
    (h : D + tp[T, 1 / 2] * R < ⊤) : D < ⊤ ∧ R < ⊤ := by
  refine ⟨(le_self_add : D ≤ D + _).trans_lt h, ?_⟩
  have hR := (le_add_self : tp[T, 1 / 2] * R ≤ D + _).trans_lt h
  apply lt_top_iff_ne_top.mpr
  intro he
  rw [he, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hT _)).ne'] at hR
  exact (lt_irrefl ⊤) hR

/-- Internal (polarised p7; `local:eq-power-type-p7` L9986–9987, estimate L10036–10046). One
pure-remainder factor `x₀ = Σ'_N Wr₀_N` and two remainders `w_i`. Route: A-021 (1) at
`(−1+ϱ₂, −3λ, −λ)` and the weighted sup bounds of P8 step 3; no support premise is used. -/
theorem nlPowerCubic_trilinear_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∀ T3 : (Y ⊗[ℝ] Y) ⊗[ℝ] Y →ₗ[ℝ] Y, ∀ χ ∈ dyadicCutoffClass,
        ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
          {k : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {Wr₀ Wd₁ Wr₁ Wd₂ Wr₂ : ℕ → ℝ → Torus2 → Y},
        0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
        lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
        (IsCovHeatKernelCurv S S.bracket T B k ∨ IsCovHeatKernel (oneFormAct S.bracket) T B k) →
          let κ := kappaOf ϰ
          let x₀ : ℝ → Torus2 → Y := fun t x =>
            ∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}, Wr₀ j t x
          let wsum : (ℕ → ℝ → Torus2 → Y) → (ℕ → ℝ → Torus2 → Y) → ℝ → Torus2 → Y :=
            fun Wd Wr t x =>
              ∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}, (Wd j t x + Wr j t x)
          let Wn : (ℕ → ℝ → Torus2 → Y) → (ℕ → ℝ → Torus2 → Y) → ℝ≥0∞ := fun Wd Wr =>
            solNorm (yAct S) B T (5 * κ) (-lambdaOf ϰ) Wd +
              ENNReal.ofReal (T ^ (1 / 2 : ℝ)) *
                solNorm (yAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ) Wr
          nlNorm (yAct S) B (yKernel k p) χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
              (fun t x => T3 ((x₀ t x ⊗ₜ[ℝ] wsum Wd₁ Wr₁ t x) ⊗ₜ[ℝ] wsum Wd₂ Wr₂ t x)) ≤
            ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) *
              (ENNReal.ofReal (T ^ (1 / 2 : ℝ)) *
                solNorm (yAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ) Wr₀) *
              Wn Wd₁ Wr₁ * Wn Wd₂ Wr₂ := by
  filter_upwards [Section7Draft.weighted_covariant_schauder_one S] with C₀ hOne
  filter_upwards [hOne, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8)] with ϰ hOne hϰ
  let κ := kappaOf ϰ
  let lam := lambdaOf ϰ
  let α := -1 + reg2Of ϰ
  let β := 1 - reg1Of ϰ
  let δ := deltaLossOf ϰ
  let q := (1 - lambda1Of ϰ) / 2
  let l := reg1Of ϰ / 2
  let a := -(α + 2 * lam) / 2 - δ
  have h₄ := powerRemainder_param_pow hϰ (m := 4) (by decide)
  have h₃₂ := powerRemainder_param_pow hϰ (m := 32) (by decide)
  have h₂₅₆ := powerRemainder_param_pow hϰ (m := 256) (by decide)
  have h₂ : ϰ ^ (2 : ℕ) ≤ 1 := pow_le_one₀ hϰ.1.le (hϰ.2.le.trans (by norm_num))
  have hκ : 0 < κ := pow_pos hϰ.1 _
  have hlam : 0 ≤ lam := pow_nonneg hϰ.1.le _
  have hβ : 0 < β := by dsimp [β, reg1Of]; linarith
  have hl : 0 ≤ l := by dsimp [l, reg1Of]; positivity
  have hs : 0 ≤ -(α + 2 * lam) := by dsimp [α, reg2Of, lam, lambdaOf]; linarith
  have hq : q ≤ a + -3 * l := by
    dsimp [q, a, α, reg2Of, lam, lambdaOf, δ, deltaLossOf, l, reg1Of, lambda1Of]
    linarith only [h₄, h₃₂, h₂₅₆, sq_nonneg ϰ]
  have hη : -2 < -3 * lam := by dsimp [lam, lambdaOf]; linarith
  have hν : -2 < -lam := by linarith
  have hl' : β / 2 = 1 / 2 - l := by dsimp [β, l]; ring
  obtain ⟨Cd, hCd, hD⟩ := iSup_weighted_enorm_tsum_le (𝔤 := 𝔤) (E := Y)
    (show 0 < 5 * κ by positivity)
  obtain ⟨Cr, hCr, hR⟩ := iSup_weighted_enorm_tsum_le (𝔤 := 𝔤) (E := Y) hβ
  intro T3 χ hχ
  obtain ⟨C₁, hAnchor⟩ := hOne α (-3 * lam) (-lam) hη (by linarith) hν
    (neg_nonpos.mpr hlam) χ hχ
  let tensorNormedSpace : NormedSpace ℝ ((Y ⊗[ℝ] Y) ⊗[ℝ] Y) :=
    (TensorProduct.instInnerProductSpace (𝕜 := ℝ)).toNormedSpace
  let A : (Y ⊗[ℝ] Y) ⊗[ℝ] Y →L[ℝ] Y := T3.toContinuousLinearMap
  let M := ‖A‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let D := M * Cr * (max Cd Cr * max Cd Cr)
  let C := max C₁ 1 * (128 : ℝ) ^ (-(α + 2 * lam) / 2)
  have hmax : 0 < max Cd Cr := hCd.trans_le (le_max_left _ _)
  have hC : 0 < C := mul_pos (zero_lt_one.trans_le (le_max_right _ _)) (by positivity)
  have hDpos : 0 < D := mul_pos (mul_pos hM hCr) (mul_pos hmax hmax)
  refine ⟨C * D, mul_pos hC hDpos, ?_⟩
  intro T A₀ B p k Wr₀ Wd₁ Wr₁ Wd₂ Wr₂ hT hTmax hB hLoss hp hk
  let Z (Wd Wr : ℕ → ℝ → Torus2 → Y) :=
    solNorm (yAct S) B T (5 * κ) (-lam) Wd + tp[T, 1 / 2] * solNorm (yAct S) B T β (-lam) Wr
  let X := tp[T, 1 / 2] * solNorm (yAct S) B T β (-lam) Wr₀
  let f₀ := xStructureReconstruct T Wr₀
  let f₁ := xStructureReconstruct T (Wd₁ + Wr₁)
  let f₂ := xStructureReconstruct T (Wd₂ + Wr₂)
  let F : ℝ → Torus2 → Y := fun t x => T3 ((f₀ t x ⊗ₜ[ℝ] f₁ t x) ⊗ₜ[ℝ] f₂ t x)
  let K := yKernel k p
  change nlNorm (yAct S) B K χ T α (-lam) F ≤
    ENNReal.ofReal (C * D) * tp[T, q] * X * Z Wd₁ Wr₁ * Z Wd₂ Wr₂
  have hP : tp[T, 1 / 2] ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hT _)).ne'
  apply powerRemainder_finite_factors (mul_ne_zero
    (ENNReal.ofReal_pos.mpr (mul_pos hC hDpos)).ne'
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hT q)).ne')
  · intro hz
    apply powerRemainder_nl_zero
    intro t ht x
    rcases hz with h0 | h1 | h2
    · have hr := (mul_eq_zero.mp h0).resolve_left hP
      simp [F, f₀, powerRemainder_reconstruct_zero hr ht x]
    · simp [F, f₁, powerRemainder_pair_zero hT h1 ht x]
    · simp [F, f₂, powerRemainder_pair_zero hT h2 ht x]
  intro hX h₁ h₂'
  obtain ⟨hd₁, hr₁⟩ := powerRemainder_pair_finite hT h₁
  obtain ⟨hd₂, hr₂⟩ := powerRemainder_pair_finite hT h₂'
  have hr₀ : solNorm (yAct S) B T β (-lam) Wr₀ < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro h
    exact hX.ne (by simp only [X, h, ENNReal.mul_top hP])
  have hT₁ : T ≤ 1 := hTmax.trans (by norm_num)
  have hRpoint (Wr : ℕ → ℝ → Torus2 → Y) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
      ‖t ^ (lam / 2) • xStructureReconstruct T Wr t x‖ₑ ≤
        ENNReal.ofReal Cr * tp[T, 1 / 2 - l] * solNorm (yAct S) B T β (-lam) Wr := by
    rw [← hl']
    let f (t : ℝ) (x : Torus2) := ‖t ^ (lam / 2) • xStructureReconstruct T Wr t x‖ₑ
    exact (le_iSup₂_of_le (f := fun t _ => ⨆ x, f t x) t ht (le_iSup (f t) x)).trans
      (by simpa only [neg_neg, f, xStructureReconstruct] using
        hR (yAct S) B (η := -lam) Wr hT hTmax)
  have hpair (Wd Wr : ℕ → ℝ → Torus2 → Y)
      (hd : solNorm (yAct S) B T (5 * κ) (-lam) Wd < ⊤)
      (hr : solNorm (yAct S) B T β (-lam) Wr < ⊤)
      (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
      ‖t ^ (lam / 2) • xStructureReconstruct T (Wd + Wr) t x‖ₑ ≤
        ENNReal.ofReal (max Cd Cr) * tp[T, -l] * Z Wd Wr := by
    let f (t : ℝ) (x : Torus2) := ‖t ^ (lam / 2) • xStructureReconstruct T Wd t x‖ₑ
    have hdp : f t x ≤
        ENNReal.ofReal Cd * tp[T, 5 * κ / 2] * solNorm (yAct S) B T (5 * κ) (-lam) Wd :=
      (le_iSup₂_of_le (f := fun t _ => ⨆ x, f t x) t ht (le_iSup (f t) x)).trans
        (by simpa only [neg_neg, f, xStructureReconstruct] using
          hD (yAct S) B (η := -lam) Wd hT hTmax)
    rw [powerRemainder_reconstruct_add hT hTmax (by positivity) hβ hd hr ht x, smul_add]
    exact ((enorm_add_le (t ^ (lam / 2) • xStructureReconstruct T Wd t x)
      (t ^ (lam / 2) • xStructureReconstruct T Wr t x)).trans
      (add_le_add hdp (hRpoint Wr t ht x))).trans
        (powerRemainder_sum_bound hT hT₁ (by linarith : -l ≤ 5 * κ / 2))
  have hmeasPair (Wd Wr : ℕ → ℝ → Torus2 → Y)
      (hd : solNorm (yAct S) B T (5 * κ) (-lam) Wd < ⊤)
      (hr : solNorm (yAct S) B T β (-lam) Wr < ⊤) :
      AEStronglyMeasurable (Function.uncurry (xStructureReconstruct T (Wd + Wr)))
        (schauderCylinder T) := by
    refine ((powerRemainder_reconstruct_aestronglyMeasurable hd).add
      (powerRemainder_reconstruct_aestronglyMeasurable hr)).congr ?_
    rw [schauderCylinder, Measure.restrict_prod_eq_prod_univ]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with z hz
    exact (powerRemainder_reconstruct_add hT hTmax (by positivity) hβ hd hr hz.1 z.2).symm
  have hm₀ := powerRemainder_reconstruct_aestronglyMeasurable hr₀
  have hm₁ := hmeasPair Wd₁ Wr₁ hd₁ hr₁
  have hm₂ := hmeasPair Wd₂ Wr₂ hd₂ hr₂
  have hFmeas : AEStronglyMeasurable (Function.uncurry F) (schauderCylinder T) :=
    A.continuous.comp_aestronglyMeasurable (TensorProduct.continuous_tmul.comp_aestronglyMeasurable
      ((TensorProduct.continuous_tmul.comp_aestronglyMeasurable (hm₀.prodMk hm₁)).prodMk hm₂))
  have hweight : AEStronglyMeasurable (fun z : ℝ × Torus2 => z.1 ^ (-(-3 * lam) / 2))
      (schauderCylinder T) := by
    rw [schauderCylinder, Measure.restrict_prod_eq_prod_univ]
    apply ContinuousOn.aestronglyMeasurable _ (measurableSet_Ioc.prod MeasurableSet.univ)
    exact continuous_fst.continuousOn.rpow_const fun _ hz => Or.inl hz.1.1.ne'
  let R := schauderWeightedJointENorm T (-3 * lam) F
  have hRbound : R ≤ ENNReal.ofReal D * tp[T, -3 * l] * X * Z Wd₁ Wr₁ * Z Wd₂ Wr₂ := by
    change eLpNorm (fun z : ℝ × Torus2 => z.1 ^ (-(-3 * lam) / 2) • F z.1 z.2) ⊤
      (schauderCylinder T) ≤ _
    have hm : AEStronglyMeasurable (fun z : ℝ × Torus2 => z.1 ^ (-(-3 * lam) / 2) • F z.1 z.2)
        (schauderCylinder T) := hweight.smul hFmeas
    rw [eLpNorm_exponent_top hm]
    apply eLpNormEssSup_le_of_ae_enorm_bound
    rw [schauderCylinder, Measure.restrict_prod_eq_prod_univ]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with z hz
    let u := z.1 ^ (lam / 2) • f₀ z.1 z.2
    let v := z.1 ^ (lam / 2) • f₁ z.1 z.2
    let w := z.1 ^ (lam / 2) • f₂ z.1 z.2
    have hnorm : ‖A ((u ⊗ₜ[ℝ] v) ⊗ₜ[ℝ] w)‖ₑ ≤ ENNReal.ofReal M * ‖u‖ₑ * ‖v‖ₑ * ‖w‖ₑ := by
      have hM' : ‖A‖ₑ ≤ ENNReal.ofReal M := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
      simpa only [TensorProduct.enorm_tmul, mul_assoc] using
        (A.le_opENorm ((u ⊗ₜ[ℝ] v) ⊗ₜ[ℝ] w)).trans (mul_le_mul' hM' le_rfl)
    change ‖z.1 ^ (-(-3 * lam) / 2) •
      T3 ((f₀ z.1 z.2 ⊗ₜ[ℝ] f₁ z.1 z.2) ⊗ₜ[ℝ] f₂ z.1 z.2)‖ₑ ≤ _
    rw [show -(-3 * lam) / 2 = lam / 2 + lam / 2 + lam / 2 by ring,
      powerRemainder_tmul3_weight T3 hz.1.1]
    calc
      _ ≤ ENNReal.ofReal M * (ENNReal.ofReal Cr * tp[T, 1 / 2 - l] *
            solNorm (yAct S) B T β (-lam) Wr₀) *
          (ENNReal.ofReal (max Cd Cr) * tp[T, -l] * Z Wd₁ Wr₁) *
          (ENNReal.ofReal (max Cd Cr) * tp[T, -l] * Z Wd₂ Wr₂) :=
        hnorm.trans (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (hRpoint Wr₀ z.1 hz.1 z.2))
          (hpair Wd₁ Wr₁ hd₁ hr₁ z.1 hz.1 z.2)) (hpair Wd₂ Wr₂ hd₂ hr₂ z.1 hz.1 z.2))
      _ = _ := by
        rw [show tp[T, 1 / 2 - l] = tp[T, 1 / 2] * tp[T, -l] by
          rw [powerRemainder_time_mul hT, sub_eq_add_neg]]
        rw [show tp[T, -3 * l] = tp[T, -l] * tp[T, -l] * tp[T, -l] by
          rw [powerRemainder_time_mul hT, powerRemainder_time_mul hT,
            show -l + -l + -l = -3 * l by ring]]
        dsimp only [D, X]
        rw [ENNReal.ofReal_mul (mul_nonneg hM.le hCr.le), ENNReal.ofReal_mul hM.le,
          ENNReal.ofReal_mul hmax.le]
        ac_rfl
  have hNL : nlNorm (yAct S) B K χ T α (-lam) F ≤ ENNReal.ofReal C * tp[T, a] * R := by
    apply powerRemainder_nl_rescale hT hTmax hs (le_trans zero_le_one (le_max_right _ _)) hLoss
    intro j hj
    obtain ⟨hc, hf⟩ := hAnchor (φ := F) hT hTmax hB hp hj
    have horder : 0 < 2 + -3 * lam := by linarith
    have hb := hk.elim (fun h => (hc k h).1 horder) (fun h => (hf k h).1 horder)
    rw [show -lam - -3 * lam = 2 * lam by ring,
      powerRemainder_max_scale hT hTmax hj (by positivity)] at hb
    exact hb.trans (mul_le_mul_left (mul_le_mul_left
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _) _) _)
  exact powerRemainder_close hT hT₁ hq hC.le hNL hRbound

private theorem powerRemainder_weighted_pair_holder
    (act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y) {κ β lam c : ℝ}
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hβ : 2 * κ < β) (hβ₁ : β ≤ 1) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
      (Wd Wr : ℕ → ℝ → Torus2 → Y), 0 < T → T ≤ 1 / 128 →
      (∀ j, lowDyadicScale T ≤ d j → ∀ t ∈ Icc (0 : ℝ) T, t < c / d j ^ 2 → Wd j t = 0) →
      (∀ j, lowDyadicScale T ≤ d j → ∀ t ∈ Icc (0 : ℝ) T, t < c / d j ^ 2 → Wr j t = 0) →
      let Z := solNorm act B T (5 * κ) (-lam) Wd + tp[T, 1 / 2] * solNorm act B T β (-lam) Wr
      let f : ℝ → Torus2 → Y := fun t x =>
        if t = 0 then 0 else t ^ (lam / 2) • xStructureReconstruct T (Wd + Wr) t x
      Z < ⊤ →
      ContinuousOn (Function.uncurry f) (Icc (0 : ℝ) T ×ˢ univ) ∧
        timeRegLrENorm T κ ⊤ f ≤ ENNReal.ofReal C * tp[T, -((1 - β) / 2 + κ)] * Z := by
  obtain ⟨Cd, hCd, hD⟩ := xStructure_weighted_reconstruction_holder act
    (α := 5 * κ) (η := -lam) hκ hκ₁ (by linarith) hc
  obtain ⟨Cr, hCr, hR⟩ := xStructure_weighted_reconstruction_holder act
    (α := β) (η := -lam) hκ hκ₁ hβ hc
  refine ⟨max Cd Cr, hCd.trans_le (le_max_left _ _), ?_⟩
  intro T B Wd Wr hT hTmax hd hr Z f hz
  let l := (1 - β) / 2 + κ
  have hβ' : (β - 2 * κ) / 2 = 1 / 2 - l := by dsimp [l]; ring
  have hl : 0 ≤ l := by dsimp [l]; linarith
  have hβpos : 0 < β := by linarith
  have hT₁ : T ≤ 1 := hTmax.trans (by norm_num)
  obtain ⟨hdf, hrf⟩ := powerRemainder_pair_finite hT hz
  obtain ⟨hdc, hdn⟩ := hD Wd hT hTmax
    (fun j hj t ht => hd j hj t (Ioc_subset_Icc_self ht)) hdf
  obtain ⟨hrc, hrn⟩ := hR Wr hT hTmax
    (fun j hj t ht => hr j hj t (Ioc_subset_Icc_self ht)) hrf
  let fd (t : ℝ) (x : Torus2) :=
    if t = 0 then 0 else t ^ (-(-lam) / 2) • xStructureReconstruct T Wd t x
  let fr (t : ℝ) (x : Torus2) :=
    if t = 0 then 0 else t ^ (-(-lam) / 2) • xStructureReconstruct T Wr t x
  have he (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : Torus2) : f t x = (fd + fr) t x := by
    by_cases ht0 : t = 0
    · simp [f, fd, fr, ht0]
    have hp' : t ∈ Ioc (0 : ℝ) T := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩
    simp only [f, fd, fr, ht0, ite_false, Pi.add_apply, neg_neg]
    rw [powerRemainder_reconstruct_add hT hTmax (by positivity) hβpos hdf hrf hp' x, smul_add]
  refine ⟨(hdc.add hrc).congr (fun z hz' => he z.1 hz'.1 z.2), ?_⟩
  have heq : timeRegLrENorm T κ ⊤ (f) = timeRegLrENorm T κ ⊤ (fd + fr) := by
    simp only [timeRegLrENorm, hκ.not_gt, hκ.ne', ite_false, timeHolderLrENorm]
    have htEq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : f t = (fd + fr) t := funext (he t ht)
    congr 1
    · exact iSup_congr fun t => iSup_congr fun ht => congrArg (eLpNorm · ⊤ volume) (htEq t ht)
    · refine iSup_congr fun s => iSup_congr fun hs => iSup_congr fun t => iSup_congr fun ht => ?_
      rw [htEq t ⟨hs.1.trans ht.1.le, ht.2⟩, htEq s hs]
  rw [heq]
  refine (timeRegLrENorm_add_le T κ (by simp) fd fr).trans
    ((add_le_add hdn hrn).trans ?_)
  rw [ENNReal.ofReal_mul hCd.le, ENNReal.ofReal_mul hCr.le, hβ']
  exact powerRemainder_sum_bound hT hT₁ (by linarith : -l ≤ (5 * κ - 2 * κ) / 2)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem powerRemainder_mixed_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : E →L[ℝ] Y →L[ℝ] Y) {T lam κ G : ℝ} {A : ℝ≥0∞}
    {u : ℝ → Torus2 → E} {g F : ℝ → Torus2 → Y}
    (hT : 0 < T) (hlam : -2 < -2 * lam) (hκ : 0 < κ)
    (hu : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) T ×ˢ univ))
    (hg : ContinuousOn (Function.uncurry g) (Ioc (0 : ℝ) T ×ˢ univ))
    (hgBound : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, ‖g t x‖ ≤ G)
    (huNorm : timeRegLrENorm T κ ⊤ u ≤ A) (hAfin : A < ⊤)
    (hWV : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, t ^ (-(-2 * lam) / 2) • F t x = Q (u t x) (g t x)) :
    Integrable (Function.uncurry F) (schauderCylinder T) := by
  let Vw : ℝ → Torus2 → Y := fun t x => Q (u t x) (g t x)
  have hVcont : ContinuousOn (Function.uncurry Vw) (Ioc (0 : ℝ) T ×ˢ univ) :=
    Q.continuous₂.comp_continuousOn ((hu.mono (prod_mono Ioc_subset_Icc_self Subset.rfl)).prodMk hg)
  have hFcont : ContinuousOn (Function.uncurry F) (Ioc (0 : ℝ) T ×ˢ univ) := by
    have hw : ContinuousOn (fun z : ℝ × Torus2 => z.1 ^ (-lam))
        (Ioc (0 : ℝ) T ×ˢ univ) :=
      continuous_fst.continuousOn.rpow_const fun _ hz => Or.inl hz.1.1.ne'
    refine (hw.smul hVcont).congr fun z hz => ?_
    change F z.1 z.2 = z.1 ^ (-lam) • Q (u z.1 z.2) (g z.1 z.2)
    rw [← hWV z.1 hz.1 z.2, smul_smul, ← Real.rpow_add hz.1.1,
      show -lam + -(-2 * lam) / 2 = 0 by ring, Real.rpow_zero, one_smul]
  have hfinite : weightedPointwiseENorm T (-2 * lam) F < ⊤ := by
    have hUs := (powerRemainder_holder_points hκ hu huNorm).1
    obtain ⟨C, hC, hQ⟩ := Q.isBoundedBilinearMap.bound
    have hM : weightedPointwiseENorm T (-2 * lam) F ≤
        ENNReal.ofReal C * A * ENNReal.ofReal G := by
      refine iSup₂_le fun t ht => iSup_le fun x => ?_
      change tp[t, -(-2 * lam) / 2] * ‖F t x‖ₑ ≤ _
      rw [← Real.enorm_eq_ofReal (Real.rpow_nonneg ht.1.le _), ← enorm_smul, hWV t ht x]
      have hval : ‖Q (u t x) (g t x)‖ₑ ≤ ENNReal.ofReal C * ‖u t x‖ₑ * ‖g t x‖ₑ := by
        simpa only [ENNReal.ofReal_mul (mul_nonneg hC.le (norm_nonneg (u t x))),
          ENNReal.ofReal_mul hC.le, ofReal_norm] using ENNReal.ofReal_le_ofReal (hQ (u t x) (g t x))
      have hgb : ‖g t x‖ₑ ≤ ENNReal.ofReal G := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hgBound t ht x)
      exact hval.trans (mul_le_mul' (mul_le_mul' le_rfl (hUs t (Ioc_subset_Icc_self ht) x)) hgb)
    refine hM.trans_lt (ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top)
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hAfin
  exact paracontrolled_integrable_of_pointwise_bound hT hlam F hFcont hfinite

/-- Internal (polarised p6; `local:eq-power-type-p6` L9979–9981, estimate L10026–10034). One
linear input `g = Σ_{k ∈ cap J} U_k` and two independent remainders
`w_i = Σ'_N (Wd_{i,N} + Wr_{i,N})`. Route as P7c p6 (A-021 (2) at `(−1+ϱ₂, −3κ/2, −2λ, −λ, r)`,
temporal product at `(−3κ/4, κ)` with `f = t^{λ}(w₁ ⊗ w₂)`). -/
theorem nlPowerMixed_trilinear_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∀ T3 : (Y ⊗[ℝ] Y) ⊗[ℝ] Y →ₗ[ℝ] Y, ∀ χ ∈ dyadicCutoffClass, ∀ c : ℝ, 0 < c →
        ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
          {k : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {U Wd₁ Wr₁ Wd₂ Wr₂ : ℕ → ℝ → Torus2 → Y} (J : ℕ),
        0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
        lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
        (IsCovHeatKernelCurv S S.bracket T B k ∨ IsCovHeatKernel (oneFormAct S.bracket) T B k) →
        (∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Icc (0 : ℝ) T,
          t < c / ((2 : ℝ) ^ j) ^ 2 → Wd₁ j t = 0) →
        (∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Icc (0 : ℝ) T,
          t < c / ((2 : ℝ) ^ j) ^ 2 → Wr₁ j t = 0) →
        (∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Icc (0 : ℝ) T,
          t < c / ((2 : ℝ) ^ j) ^ 2 → Wd₂ j t = 0) →
        (∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Icc (0 : ℝ) T,
          t < c / ((2 : ℝ) ^ j) ^ 2 → Wr₂ j t = 0) →
          let κ := kappaOf ϰ
          let cap := (Finset.range (J + 1)).filter fun j => lowDyadicScale T ≤ (2 : ℝ) ^ j
          let g : ℝ → Torus2 → Y := fun t x => ∑ j ∈ cap, U j t x
          let wsum : (ℕ → ℝ → Torus2 → Y) → (ℕ → ℝ → Torus2 → Y) → ℝ → Torus2 → Y :=
            fun Wd Wr t x =>
              ∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}, (Wd j t x + Wr j t x)
          let Wn : (ℕ → ℝ → Torus2 → Y) → (ℕ → ℝ → Torus2 → Y) → ℝ≥0∞ := fun Wd Wr =>
            solNorm (yAct S) B T (5 * κ) (-lambdaOf ϰ) Wd +
              ENNReal.ofReal (T ^ (1 / 2 : ℝ)) *
                solNorm (yAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ) Wr
          nlNorm (yAct S) B (yKernel k p) χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
              (fun t x => T3 ((g t x ⊗ₜ[ℝ] wsum Wd₁ Wr₁ t x) ⊗ₜ[ℝ] wsum Wd₂ Wr₂ t x)) ≤
            ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) *
              modSolNorm (yAct S) B ϰ T (-κ) U * Wn Wd₁ Wr₁ * Wn Wd₂ Wr₂ := by
  filter_upwards [Section7Draft.weighted_covariant_schauder_two S] with C₀ hTwo
  filter_upwards [hTwo, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8)] with ϰ hTwo hϰ
  let κ := kappaOf ϰ
  let lam := lambdaOf ϰ
  let α := -1 + reg2Of ϰ
  let β := 1 - reg1Of ϰ
  let δ := deltaLossOf ϰ
  let q := (1 - lambda1Of ϰ) / 2
  let r := ENNReal.ofReal (rOf ϰ)
  let b := -3 * κ / 4
  let l := reg1Of ϰ / 2 + κ
  let s := lam + (3 * κ / 2 + 2 / rOf ϰ)
  let a := -(α + s) / 2 - δ
  have h₄ := powerRemainder_param_pow hϰ (m := 4) (by decide)
  have h₃₂ := powerRemainder_param_pow hϰ (m := 32) (by decide)
  have h₆₄ := powerRemainder_param_pow hϰ (m := 64) (by decide)
  have h₁₂₈ := powerRemainder_param_pow hϰ (m := 128) (by decide)
  have h₂₅₆ := powerRemainder_param_pow hϰ (m := 256) (by decide)
  have hϰ₁ : ϰ ≤ 1 := hϰ.2.le.trans (by norm_num)
  have h₂ : ϰ ^ (2 : ℕ) ≤ 1 := pow_le_one₀ hϰ.1.le hϰ₁
  have hκ : 0 < κ := pow_pos hϰ.1 _
  have hκsmall : κ ≤ 1 / 64 := by dsimp [κ, kappaOf]; linarith
  have hlam : 0 ≤ lam := pow_nonneg hϰ.1.le _
  have hLamsmall : lam ≤ 1 / 64 := by dsimp [lam, lambdaOf]; linarith
  have hβ : 2 * κ < β := by dsimp [β, reg1Of]; linarith
  have hrecip : 2 / rOf ϰ = 2 * ϰ ^ (128 : ℕ) := by
    rw [rOf, zpow_neg, div_inv_eq_mul]
    rfl
  have hs : 0 ≤ -(α + s) := by
    dsimp [α, s, reg2Of, lam, lambdaOf, κ, kappaOf]
    rw [hrecip]
    linarith
  have hq : q ≤ a + -2 * l := by
    dsimp [q, a, α, reg2Of, s, lam, lambdaOf, δ, deltaLossOf, l, reg1Of, κ, kappaOf, lambda1Of]
    rw [hrecip]
    linarith only [h₄, h₃₂, h₆₄, h₁₂₈, h₂₅₆, sq_nonneg ϰ]
  have hr := one_le_rOf hϰ.1 hϰ₁
  have hr' : 1 ≤ r := ENNReal.one_le_ofReal.mpr hr
  have hb : b < 0 := by dsimp [b]; linarith
  obtain ⟨Cg, hCg, hG⟩ := timeRegLrENorm_capped_sum_le_modSolNorm (𝔤 := 𝔤) (E := Y)
    (ϰ := ϰ) (a := -3 * κ / 2) hr (by linarith) (by change -3 * κ / 2 < -κ; linarith)
  intro T3 χ hχ c hc
  obtain ⟨C₂, hAnchor⟩ := hTwo α (-3 * κ / 2) (-2 * lam) (-lam)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (neg_nonpos.mpr hlam) r hr' χ hχ
  obtain ⟨Cw, hCw, hPair⟩ := powerRemainder_weighted_pair_holder (yAct S) (lam := lam)
    hκ (by linarith) hβ (sub_le_self _ (pow_nonneg hϰ.1.le _)) hc
  let pairNormedSpace : NormedSpace ℝ (Y ⊗[ℝ] Y) :=
    (TensorProduct.instInnerProductSpace (𝕜 := ℝ)).toNormedSpace
  let tensorNormedSpace : NormedSpace ℝ ((Y ⊗[ℝ] Y) ⊗[ℝ] Y) :=
    (TensorProduct.instInnerProductSpace (𝕜 := ℝ)).toNormedSpace
  let L := T3.comp ((TensorProduct.assoc ℝ Y Y Y).symm.toLinearMap.comp
    (TensorProduct.comm ℝ Y₂ Y).toLinearMap)
  let M : Y₂ →ₗ[ℝ] Y →ₗ[ℝ] Y :=
    (LinearMap.llcomp ℝ Y ((Y ⊗[ℝ] Y) ⊗[ℝ] Y) Y L).comp (TensorProduct.mk ℝ Y₂ Y)
  let Q := M.toContinuousBilinearMap
  have hQ (u v w : Y) : Q (v ⊗ₜ[ℝ] w) u = T3 ((u ⊗ₜ[ℝ] v) ⊗ₜ[ℝ] w) := by
    simp [Q, M, L, LinearMap.toContinuousBilinearMap_apply]
  obtain ⟨Cp, hCp, hProd⟩ := exists_timeRegLrENorm_bilinear_le_of_bounded Q (a := b) (b := κ)
    (by dsimp [b]; linarith) hb hκ (by linarith) (by dsimp [b]; linarith) hr'
  let C := max C₂ 1 * (128 : ℝ) ^ (-(α + s) / 2)
  let D := Cp * 3 * (Cw * Cw) * Cg
  have hC : 0 < C := mul_pos (zero_lt_one.trans_le (le_max_right _ _)) (by positivity)
  have hDpos : 0 < D := by dsimp [D]; positivity
  refine ⟨C * D, mul_pos hC hDpos, ?_⟩
  intro T A₀ B p k U Wd₁ Wr₁ Wd₂ Wr₂ J hT hTmax hB hLoss hp hk hd₁ hr₁ hd₂ hr₂
  let X := modSolNorm (yAct S) B ϰ T (-κ) U
  let Z (Wd Wr : ℕ → ℝ → Torus2 → Y) :=
    solNorm (yAct S) B T (5 * κ) (-lam) Wd + tp[T, 1 / 2] * solNorm (yAct S) B T β (-lam) Wr
  let g : ℝ → Torus2 → Y := fun t x =>
    ∑ j ∈ (Finset.range (J + 1)).filter (fun j => lowDyadicScale T ≤ d j), U j t x
  let w₁ := xStructureReconstruct T (Wd₁ + Wr₁)
  let w₂ := xStructureReconstruct T (Wd₂ + Wr₂)
  let F : ℝ → Torus2 → Y := fun t x => T3 ((g t x ⊗ₜ[ℝ] w₁ t x) ⊗ₜ[ℝ] w₂ t x)
  let K := yKernel k p
  change nlNorm (yAct S) B K χ T α (-lam) F ≤
    ENNReal.ofReal (C * D) * tp[T, q] * X * Z Wd₁ Wr₁ * Z Wd₂ Wr₂
  apply powerRemainder_finite_factors (mul_ne_zero
    (ENNReal.ofReal_pos.mpr (mul_pos hC hDpos)).ne'
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hT q)).ne')
  · intro hz
    apply powerRemainder_nl_zero
    intro t ht x
    rcases hz with h0 | h1 | h2
    · have hfinite : X < ⊤ := by rw [h0]; exact ENNReal.zero_lt_top
      have hg := (powerRemainder_capped J hfinite).2 t ht x
      change ‖g t x‖ ≤ _ at hg
      rw [show modSolNorm (yAct S) B ϰ T (-κ) U = 0 from h0] at hg
      simp only [ENNReal.toReal_zero, mul_zero, norm_le_zero_iff] at hg
      simp [F, hg]
    · simp [F, w₁, powerRemainder_pair_zero hT h1 ht x]
    · simp [F, w₂, powerRemainder_pair_zero hT h2 ht x]
  intro hX h₁ h₂'
  have hT₁ : T ≤ 1 := hTmax.trans (by norm_num)
  let f (Wd Wr : ℕ → ℝ → Torus2 → Y) (t : ℝ) (x : Torus2) :=
    if t = 0 then 0 else t ^ (lam / 2) • xStructureReconstruct T (Wd + Wr) t x
  let P := ENNReal.ofReal Cw * tp[T, -l]
  have hlEq : (1 - β) / 2 + κ = l := by dsimp [β, l]; ring
  obtain ⟨hf₁, hW₁⟩ := hPair Wd₁ Wr₁ hT hTmax hd₁ hr₁ h₁
  obtain ⟨hf₂, hW₂⟩ := hPair Wd₂ Wr₂ hT hTmax hd₂ hr₂ h₂'
  rw [hlEq] at hW₁ hW₂
  let A₁ := P * Z Wd₁ Wr₁
  let A₂ := P * Z Wd₂ Wr₂
  let u : ℝ → Torus2 → Y₂ := fun t x => f Wd₁ Wr₁ t x ⊗ₜ[ℝ] f Wd₂ Wr₂ t x
  have hu : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) T ×ˢ univ) :=
    (TensorProduct.continuous_tmul (𝕜 := ℝ)).comp_continuousOn (hf₁.prodMk hf₂)
  have huNorm : timeRegLrENorm T κ ⊤ u ≤ 3 * A₁ * A₂ :=
    powerRemainder_holder_tmul hκ hf₁ hf₂ hW₁ hW₂
  have hAfin : A₁ < ⊤ ∧ A₂ < ⊤ :=
    ⟨ENNReal.mul_lt_top (by dsimp [P]; finiteness) h₁,
      ENNReal.mul_lt_top (by dsimp [P]; finiteness) h₂'⟩
  have huFin : timeRegLrENorm T κ ⊤ u < ⊤ :=
    huNorm.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hAfin.1) hAfin.2)
  have hgNorm : timeRegLrENorm T b r g ≤ ENNReal.ofReal Cg * X := by
    simpa only [show -3 * κ / 2 / 2 = b by dsimp [b]; ring] using hG (yAct S) B T U J
  have hgFin := hgNorm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hX)
  obtain ⟨hg, hgBound⟩ := powerRemainder_capped J hX
  let G :=
    (∑ j ∈ (Finset.range (J + 1)).filter (fun j => lowDyadicScale T ≤ d j), d j ^ κ) * X.toReal
  let Vw : ℝ → Torus2 → Y := fun t x => Q (u t x) (g t x)
  have hWV (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
      t ^ (-(-2 * lam) / 2) • F t x = Vw t x := by
    simp only [Vw, u, f, ht.1.ne', ite_false, hQ, F, w₁, w₂]
    have h := powerRemainder_tmul3_weight T3 ht.1 0 (lam / 2) (lam / 2)
      (g t x) (w₁ t x) (w₂ t x)
    simpa only [zero_add, Real.rpow_zero, one_smul,
      show lam / 2 + lam / 2 = -(-2 * lam) / 2 by ring] using h
  have hFint := powerRemainder_mixed_integrable Q hT (show -2 < -2 * lam by linarith)
    hκ hu hg (show ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, ‖g t x‖ ≤ G from hgBound)
    huNorm (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hAfin.1) hAfin.2) hWV
  let R := timeRegLrENorm T b r (fun t x => t ^ (-(-2 * lam) / 2) • F t x)
  have hRbound : R ≤ ENNReal.ofReal D * tp[T, -2 * l] * X * Z Wd₁ Wr₁ * Z Wd₂ Wr₂ := by
    change timeRegLrENorm T b r (fun t x => t ^ (-(-2 * lam) / 2) • F t x) ≤ _
    rw [timeRegLrENorm_congr_of_neg r (g := Vw) hb (fun t ht => funext (hWV t ht))]
    calc
      _ ≤ ENNReal.ofReal Cp * (3 * A₁ * A₂) * (ENNReal.ofReal Cg * X) :=
        (hProd hT hT₁ hu hg ⟨G, hgBound⟩ hgFin huFin).trans
          (mul_le_mul' (mul_le_mul' le_rfl huNorm) hgNorm)
      _ = _ := by
        dsimp only [A₁, A₂, P, D]
        rw [show tp[T, -2 * l] = tp[T, -l] * tp[T, -l] by
          rw [powerRemainder_time_mul hT, show -l + -l = -2 * l by ring]]
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ Cp * 3 * (Cw * Cw)),
          ENNReal.ofReal_mul (by positivity : 0 ≤ Cp * 3), ENNReal.ofReal_mul hCp.le,
          ENNReal.ofReal_mul hCw.le, show ENNReal.ofReal 3 = 3 by norm_num]
        ac_rfl
  have hNL : nlNorm (yAct S) B K χ T α (-lam) F ≤ ENNReal.ofReal C * tp[T, a] * R := by
    apply powerRemainder_nl_rescale hT hTmax hs (le_trans zero_le_one (le_max_right _ _)) hLoss
    intro j hj
    obtain ⟨hc', hf⟩ := hAnchor (φ := F) hT hTmax hB hp hj
    have horder : 0 < 2 + -3 * κ / 2 + -2 * lam := by linarith
    have hraw := hk.elim (fun h => (hc' k h).1 horder hFint) (fun h => (hf k h).1 horder hFint)
    rw [show -lam - -2 * lam = lam by ring, powerRemainder_max_scale hT hTmax hj hlam,
      show r.toReal = rOf ϰ from ENNReal.toReal_ofReal (zero_le_one.trans hr),
      show -(-3 * κ / 2) = 3 * κ / 2 by ring, show -3 * κ / 2 / 2 = b by dsimp [b]; ring] at hraw
    have hdj : 0 < d j := by positivity
    have hscale : tp[d j, lam] * tp[d j, 3 * κ / 2 + 2 / rOf ϰ] = tp[d j, s] :=
      powerRemainder_time_mul hdj _ _
    change _ ≤ ENNReal.ofReal (max C₂ 1) * _ * tp[d j, s] * R
    rw [← hscale, ← mul_assoc _ (tp[d j, lam])]
    exact hraw.trans (mul_le_mul_left (mul_le_mul_left
      (mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _) _) _) _)
  exact powerRemainder_close hT hT₁ hq hC.le hNL hRbound

/-- Internal (job P7c; `local:eq-power-type-p6`, `-p7` L9979–9987, estimates L10026–10046, for one
linear `T3`). With `g, w` as in P7b and `s = Σ'_N Wd_N`:
(c) `‖T3(g⊗w⊗w) + T3(w⊗g⊗w) + T3(w⊗w⊗g) + T3(w⊗w⊗w) − T3(s⊗s⊗s)‖_{𝒩^{−1+ϱ₂,−λ}}
  ≤ C T^{(1−λ₁)/2} (‖U‖_{S̃^{−κ}} + T^{1/2} ‖Wr‖_{S^{1−ϱ₁,−λ}}) Wn²`.
No term is cubic in `Wd` (`local:rem-nl-power` L9922–9929). Route: p6 by A-021 (2) at
`(−1+ϱ₂, −3κ/2, −2λ, −λ, r)`, the temporal product at `(a, b) = (−3κ/4, κ)` with
`‖g‖_{C_t^{−3κ/4}L^r} ≲ ‖U‖_{S̃^{−κ}}` (`modSolBlockNorm` at `a = −3κ/2`, summed) and
`‖t^{λ}(w⊗w)‖_{C_t^{κ}L^∞} ≲ ‖t^{λ/2}w‖²_{C_t^{κ}L^∞}` (`timeRegLrENorm_weighted_tsum_le` at
`(5κ, −λ, 2κ)`, A-019 for `Wr`); p7 by A-021 (1) at `(−1+ϱ₂, −3λ, −λ)` with
`exists_norm_tensorCubic_sub_le`, `w − s = Σ'_N Wr_N` (finite norms, by cases) and the weighted
sup bounds `‖t^{λ/2} Σ'_N Wr_N‖ ≲ T^{(1−ϱ₁)/2} ‖Wr‖`, `‖t^{λ/2} s‖ ≲ ‖Wd‖_{S^{5κ,−λ}}`. -/
theorem nlPowerRemainder_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∀ T3 : (Y ⊗[ℝ] Y) ⊗[ℝ] Y →ₗ[ℝ] Y, ∀ χ ∈ dyadicCutoffClass, ∀ c : ℝ, 0 < c →
        ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
          {k : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {U Wd Wr : ℕ → ℝ → Torus2 → Y} (J : ℕ),
        0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
        lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
        (IsCovHeatKernelCurv S S.bracket T B k ∨ IsCovHeatKernel (oneFormAct S.bracket) T B k) →
        (∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Icc (0 : ℝ) T,
          t < c / ((2 : ℝ) ^ j) ^ 2 → Wd j t = 0) →
        (∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Icc (0 : ℝ) T,
          t < c / ((2 : ℝ) ^ j) ^ 2 → Wr j t = 0) →
          let κ := kappaOf ϰ
          let cap := (Finset.range (J + 1)).filter fun j => lowDyadicScale T ≤ (2 : ℝ) ^ j
          let g : ℝ → Torus2 → Y := fun t x => ∑ j ∈ cap, U j t x
          let w : ℝ → Torus2 → Y := fun t x =>
            ∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}, (Wd j t x + Wr j t x)
          let s : ℝ → Torus2 → Y := fun t x =>
            ∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}, Wd j t x
          let F : ℝ → Torus2 → Y := fun t x =>
            T3 ((g t x ⊗ₜ[ℝ] w t x) ⊗ₜ[ℝ] w t x) + T3 ((w t x ⊗ₜ[ℝ] g t x) ⊗ₜ[ℝ] w t x) +
              T3 ((w t x ⊗ₜ[ℝ] w t x) ⊗ₜ[ℝ] g t x) +
              (T3 ((w t x ⊗ₜ[ℝ] w t x) ⊗ₜ[ℝ] w t x) - T3 ((s t x ⊗ₜ[ℝ] s t x) ⊗ₜ[ℝ] s t x))
          let Wrn := solNorm (yAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ) Wr
          let Wn := solNorm (yAct S) B T (5 * κ) (-lambdaOf ϰ) Wd +
            ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * Wrn
          nlNorm (yAct S) B (yKernel k p) χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ) F ≤
            ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) *
              (modSolNorm (yAct S) B ϰ T (-κ) U + ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * Wrn) *
              Wn ^ 2 := by
  filter_upwards [nlPowerMixed_trilinear_le S, nlPowerCubic_trilinear_le S] with C₀ hM hC
  filter_upwards [hM, hC, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8)] with ϰ hM hC hϰ
  intro T3 χ hχ c hc
  let swap := (TensorProduct.comm ℝ Y Y).rTensor Y
  let rot := (TensorProduct.comm ℝ Y Y₂).toLinearMap.comp
    (TensorProduct.assoc ℝ Y Y Y).toLinearMap
  let L₁ := T3.comp swap.toLinearMap
  let L₂ := T3.comp rot
  have hL₁ (u v w : Y) : L₁ ((u ⊗ₜ[ℝ] v) ⊗ₜ[ℝ] w) = T3 ((v ⊗ₜ[ℝ] u) ⊗ₜ[ℝ] w) := by
    simp [L₁, swap]
  have hL₂ (u v w : Y) : L₂ ((u ⊗ₜ[ℝ] v) ⊗ₜ[ℝ] w) = T3 ((v ⊗ₜ[ℝ] w) ⊗ₜ[ℝ] u) := by
    simp [L₂, rot]
  obtain ⟨Cm₀, hm₀, hM₀⟩ := hM T3 χ hχ c hc
  obtain ⟨Cm₁, hm₁, hM₁⟩ := hM L₁ χ hχ c hc
  obtain ⟨Cm₂, hm₂, hM₂⟩ := hM L₂ χ hχ c hc
  obtain ⟨Cc₀, hc₀, hC₀⟩ := hC T3 χ hχ
  obtain ⟨Cc₁, hc₁, hC₁⟩ := hC L₁ χ hχ
  obtain ⟨Cc₂, hc₂, hC₂⟩ := hC L₂ χ hχ
  let C := Cm₀ + Cm₁ + Cm₂ + (Cc₀ + Cc₁ + Cc₂)
  have hCpos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hCpos, ?_⟩
  intro T A₀ B p k U Wd Wr J hT hTmax hB hLoss hp hk hd hr
  let κ := kappaOf ϰ
  let β := 1 - reg1Of ϰ
  let lam := lambdaOf ϰ
  let α := -1 + reg2Of ϰ
  let K := yKernel k p
  let P := tp[T, 1 / 2]
  let Q := tp[T, (1 - lambda1Of ϰ) / 2]
  let U0 := modSolNorm (yAct S) B ϰ T (-κ) U
  let D := solNorm (yAct S) B T (5 * κ) (-lam) Wd
  let R := solNorm (yAct S) B T β (-lam) Wr
  let Z := D + P * R
  let X := U0 + P * R
  let g : ℝ → Torus2 → Y := fun t x =>
    ∑ j ∈ (Finset.range (J + 1)).filter (fun j => lowDyadicScale T ≤ d j), U j t x
  let w := xStructureReconstruct T (Wd + Wr)
  let s := xStructureReconstruct T Wd
  let v := xStructureReconstruct T Wr
  let f (a b c : ℝ → Torus2 → Y) (t : ℝ) (x : Torus2) :=
    T3 ((a t x ⊗ₜ[ℝ] b t x) ⊗ₜ[ℝ] c t x)
  let N := nlNorm (yAct S) B K χ T α (-lam)
  let F := f g w w + f w g w + f w w g + (f w w w - f s s s)
  change N F ≤ ENNReal.ofReal C * Q * X * Z ^ 2
  have hP : P ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hT _)).ne'
  have hQ : Q ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hT _)).ne'
  by_cases htop : Z = ⊤ ∧ X ≠ 0
  · rw [htop.1, pow_two, ENNReal.mul_top (show (⊤ : ℝ≥0∞) ≠ 0 by simp),
      ENNReal.mul_top (mul_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.mpr hCpos).ne' hQ) htop.2)]
    exact le_top
  have hsplit (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) : w t x = s t x + v t x := by
    by_cases hz : Z = ⊤
    · have hx : X = 0 := by
        by_contra h
        exact htop ⟨hz, h⟩
      have hR := (mul_eq_zero.mp (add_eq_zero.mp hx).2).resolve_left hP
      have hv : v t x = 0 := powerRemainder_reconstruct_zero hR ht x
      rw [hv, add_zero]
      unfold w s xStructureReconstruct
      have h (j : {j : ℕ // lowDyadicScale T ≤ d j}) : Wr j t x = 0 :=
        congrFun (eq_zero_of_solNorm_eq_zero hR j.2 t ht) x
      simp only [Pi.add_apply, h, add_zero]
    have hκ : 0 < κ := pow_pos hϰ.1 _
    have hp32 := powerRemainder_param_pow hϰ (m := 32) (by decide)
    have h₂ : ϰ ^ (2 : ℕ) ≤ 1 := pow_le_one₀ hϰ.1.le (hϰ.2.le.trans (by norm_num))
    have hβ : 0 < β := by dsimp [β, reg1Of]; linarith
    obtain ⟨hf₁, hf₂⟩ := powerRemainder_pair_finite hT (lt_top_iff_ne_top.mpr hz)
    exact powerRemainder_reconstruct_add hT hTmax (by positivity) hβ hf₁ hf₂ ht x
  have hF : N F = N (f g w w + f w g w + f w w g +
      (f v w w + f s v w + f s s v)) := by
    apply powerRemainder_nl_congr
    intro t ht x
    have hv : v t x = w t x - s t x := eq_sub_of_add_eq' (hsplit t ht x).symm
    simp only [F, Pi.add_apply, Pi.sub_apply, f, hv, TensorProduct.sub_tmul,
      TensorProduct.tmul_sub, map_sub]
    abel
  have hzero : solNorm (yAct S) B T β (-lam) (0 : ℕ → ℝ → Torus2 → Y) = 0 :=
    le_antisymm ((solNorm_le_iff β (-lam) 0).mpr fun j _ =>
      (solBlockNorm_zero β (-lam) (d j)).le) bot_le
  have hD : D ≤ Z := le_self_add
  have hU : U0 ≤ X := le_self_add
  have hR : P * R ≤ X := le_add_self
  have hm₀' : N (f g w w) ≤ ENNReal.ofReal Cm₀ * Q * U0 * Z * Z :=
    hM₀ (Wd₁ := Wd) (Wr₁ := Wr) (Wd₂ := Wd) (Wr₂ := Wr) J
      hT hTmax hB hLoss hp hk hd hr hd hr
  have hm₁' : N (f w g w) ≤ ENNReal.ofReal Cm₁ * Q * U0 * Z * Z := by
    rw [show f w g w = (fun t x => L₁ ((g t x ⊗ₜ[ℝ] w t x) ⊗ₜ[ℝ] w t x)) by
      funext t x; exact (hL₁ _ _ _).symm]
    exact hM₁ (Wd₁ := Wd) (Wr₁ := Wr) (Wd₂ := Wd) (Wr₂ := Wr) J
      hT hTmax hB hLoss hp hk hd hr hd hr
  have hm₂' : N (f w w g) ≤ ENNReal.ofReal Cm₂ * Q * U0 * Z * Z := by
    rw [show f w w g = (fun t x => L₂ ((g t x ⊗ₜ[ℝ] w t x) ⊗ₜ[ℝ] w t x)) by
      funext t x; exact (hL₂ _ _ _).symm]
    exact hM₂ (Wd₁ := Wd) (Wr₁ := Wr) (Wd₂ := Wd) (Wr₂ := Wr) J
      hT hTmax hB hLoss hp hk hd hr hd hr
  have hc₀' : N (f v w w) ≤ ENNReal.ofReal Cc₀ * Q * (P * R) * Z * Z :=
    hC₀ (Wr₀ := Wr) (Wd₁ := Wd) (Wr₁ := Wr) (Wd₂ := Wd) (Wr₂ := Wr)
      hT hTmax hB hLoss hp hk
  let s' := xStructureReconstruct T (Wd + 0)
  have he : s' = s := by dsimp [s', s]; rw [add_zero]
  have hc₁' : N (f s v w) ≤ ENNReal.ofReal Cc₁ * Q * (P * R) * D * Z := by
    have h : N (fun t x => L₁ ((v t x ⊗ₜ[ℝ] s' t x) ⊗ₜ[ℝ] w t x)) ≤
        ENNReal.ofReal Cc₁ * Q * (P * R) * (D + P * solNorm (yAct S) B T β (-lam) 0) * Z :=
      hC₁ (Wr₀ := Wr) (Wd₁ := Wd) (Wr₁ := 0) (Wd₂ := Wd) (Wr₂ := Wr)
      hT hTmax hB hLoss hp hk
    rw [he, hzero, mul_zero, add_zero] at h
    rw [show f s v w = (fun t x => L₁ ((v t x ⊗ₜ[ℝ] s t x) ⊗ₜ[ℝ] w t x)) by
      funext t x; exact (hL₁ _ _ _).symm]
    exact h
  have hc₂' : N (f s s v) ≤ ENNReal.ofReal Cc₂ * Q * (P * R) * D * D := by
    have h : N (fun t x => L₂ ((v t x ⊗ₜ[ℝ] s' t x) ⊗ₜ[ℝ] s' t x)) ≤
        ENNReal.ofReal Cc₂ * Q * (P * R) * (D + P * solNorm (yAct S) B T β (-lam) 0) *
          (D + P * solNorm (yAct S) B T β (-lam) 0) :=
      hC₂ (Wr₀ := Wr) (Wd₁ := Wd) (Wr₁ := 0) (Wd₂ := Wd) (Wr₂ := 0)
      hT hTmax hB hLoss hp hk
    rw [he, hzero, mul_zero, add_zero] at h
    rw [show f s s v = (fun t x => L₂ ((v t x ⊗ₜ[ℝ] s t x) ⊗ₜ[ℝ] s t x)) by
      funext t x; exact (hL₂ _ _ _).symm]
    exact h
  have hadd (a b : ℝ → Torus2 → Y) : N (a + b) ≤ N a + N b := nlNorm_add_le K χ α (-lam) a b
  have hbound {a : ℝ → Torus2 → Y} {E : ℝ} {A Z₁ Z₂ : ℝ≥0∞}
      (h : N a ≤ ENNReal.ofReal E * Q * A * Z₁ * Z₂) (hA : A ≤ X) (h₁ : Z₁ ≤ Z) (h₂ : Z₂ ≤ Z) :
      N a ≤ ENNReal.ofReal E * Q * X * Z * Z :=
    h.trans (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hA) h₁) h₂)
  let M (E : ℝ) := ENNReal.ofReal E * Q * X * Z * Z
  have hmixed : N (f g w w + f w g w + f w w g) ≤ M Cm₀ + M Cm₁ + M Cm₂ :=
    (hadd _ _).trans (add_le_add ((hadd _ _).trans
      (add_le_add (hbound hm₀' hU le_rfl le_rfl) (hbound hm₁' hU le_rfl le_rfl)))
        (hbound hm₂' hU le_rfl le_rfl))
  have hcubic : N (f v w w + f s v w + f s s v) ≤ M Cc₀ + M Cc₁ + M Cc₂ :=
    (hadd _ _).trans (add_le_add ((hadd _ _).trans
      (add_le_add (hbound hc₀' hR le_rfl le_rfl) (hbound hc₁' hR hD le_rfl)))
        (hbound hc₂' hR hD hD))
  rw [hF]
  refine ((hadd _ _).trans (add_le_add hmixed hcubic)).trans_eq ?_
  dsimp only [C, M]
  rw [pow_two, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) hm₂.le, ENNReal.ofReal_add hm₀.le hm₁.le,
    ENNReal.ofReal_add (by positivity) hc₂.le, ENNReal.ofReal_add hc₀.le hc₁.le]
  ring

end YangMillsGlobal.Proofs

end
