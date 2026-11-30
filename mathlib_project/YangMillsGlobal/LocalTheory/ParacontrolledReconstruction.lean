/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.LocalTheory.ParacontrolledTensors

import YangMillsGlobal.LocalTheory.FixedPoint
import YangMillsGlobal.LocalTheory.ProductEstimateInputs
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.LocalTheory.WeightedSpaces

/-!
# Paracontrolled reconstruction

Weighted summation of the admissible blocks and regularity of the two tensor fields
in `Yang-Mills_Global.tex` L8298–8314, L9303–9309 and L10435–10481.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology TensorProduct InnerProductSpace

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₂" => Y ⊗[ℝ] Y
local notation "d" => (fun j : ℕ => (2 : ℝ) ^ j)
local notation "Pt" => weightedPointwiseENorm

private theorem admissible_dyadic_weight {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 0 < T → T ≤ 1 / 128 →
      (∑' j : {j : ℕ // lowDyadicScale T ≤ d j}, ENNReal.ofReal ((d j.val) ^ (-s))) ≤
        ENNReal.ofReal (C * T ^ (s / 2)) := by
  classical
  obtain ⟨C, hC, hsum⟩ := sum_dyadic_ge_lowScale_rpow_le (lam := 1 - s) (by linarith)
  refine ⟨C, hC, fun {T} hT hT' => ?_⟩
  let J : Set ℕ := {j | lowDyadicScale T ≤ d j}
  change (∑' j : J, ENNReal.ofReal ((d j.val) ^ (-s))) ≤ _
  rw [tsum_subtype J (fun j => ENNReal.ofReal ((d j) ^ (-s)))]
  refine ENNReal.tsum_le_of_sum_range_le fun L => ?_
  simp only [Set.indicator_apply, J, Set.mem_ofPred_eq, ← Finset.sum_filter]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [show 1 - (1 - s) = s by ring] using
    hsum T hT _ (isGreatest_lowDyadicScale hT hT') L

/-- Review addition R2 (L10390–10398, L10472–10478). The weighted pointwise size of the
admissible reconstruction, for the integrability input of the second weighted Schauder step. -/
theorem xStructure_weighted_reconstruction_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B : ℝ → Torus2 → OneFormVal 𝔤} {T η : ℝ}
      (W : ℕ → ℝ → Torus2 → E), 0 < T → T ≤ 1 / 128 →
      Pt T η (xStructureReconstruct T W) ≤
        ENNReal.ofReal (C * T ^ (α / 2)) * solNorm act B T α η W := by
  obtain ⟨C, hC, hsum⟩ := admissible_dyadic_weight hα
  refine ⟨C, hC, fun {B T η} W hT hT' => ?_⟩
  let J := {j : ℕ // lowDyadicScale T ≤ d j}
  let Z := solNorm act B T α η W
  refine iSup₂_le fun t ht => iSup_le fun x => ?_
  change ENNReal.ofReal (t ^ (-η / 2)) * ‖∑' j : J, W j t x‖ₑ ≤ _
  refine (mul_le_mul_right enorm_tsum_le_tsum_enorm _).trans ?_
  rw [← ENNReal.tsum_mul_left]
  calc
    _ ≤ ∑' j : J, ENNReal.ofReal ((d j.val) ^ (-α)) * Z := by
      apply tsum_le_tsum
      intro j
      have hb := (solNorm_le_iff (act := act) (B := B) α η W).mp le_rfl j.val j.property
      have h := enorm_weightedWord_le_solBlockNorm (act := act) (B := B) (α := α)
        (η := η) (f := W j) (w := []) (by positivity : 0 < d j.val) (by decide) ht x
      simp only [schauderWeightedField, spaceTimeDerivativeWord, enorm_smul,
        Real.enorm_eq_ofReal (Real.rpow_nonneg ht.1.le _),
        show parabolicOrder [] = 0 from rfl, Nat.cast_zero,
        add_zero] at h
      exact h.trans (mul_le_mul_right hb _)
    _ ≤ _ := ENNReal.tsum_mul_right.trans_le (mul_le_mul_left (hsum hT hT') Z)

omit [FiniteDimensional ℝ 𝔤] in
private theorem continuousOn_weighted_init
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T η δ : ℝ} {u : ℝ → Torus2 → E}
    (hδ : 0 < δ)
    (hu : ContinuousOn (Function.uncurry u) (Ioc (0 : ℝ) T ×ˢ univ))
    (hz : ∀ t ∈ Icc (0 : ℝ) T, t < δ → u t = 0) :
    ContinuousOn (fun z : ℝ × Torus2 => z.1 ^ (-η / 2) • u z.1 z.2)
      (Icc (0 : ℝ) T ×ˢ univ) := by
  intro z hz'
  have hzmem : z.1 ∈ Icc (0 : ℝ) T := hz'.1
  by_cases hpos : 0 < z.1
  · have hset : Ioc (0 : ℝ) T ×ˢ (univ : Set Torus2) =
        (Icc (0 : ℝ) T ×ˢ (univ : Set Torus2)) ∩ {w | 0 < w.1} := by
      ext w
      simp only [mem_prod, mem_univ, and_true, mem_Ioc, mem_inter_iff, mem_Icc, mem_ofPred_eq]
      constructor
      · rintro ⟨h, ht⟩
        exact ⟨⟨h.le, ht⟩, h⟩
      · rintro ⟨⟨_, ht⟩, h⟩
        exact ⟨h, ht⟩
    have hloc : {w : ℝ × Torus2 | 0 < w.1} ∈ 𝓝 z :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds hpos
    have hcont := hu z ⟨⟨hpos, hzmem.2⟩, mem_univ _⟩
    rw [ContinuousWithinAt, hset, nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hloc)] at hcont
    exact (continuous_fst.continuousAt.rpow_const (Or.inl hpos.ne')).continuousWithinAt.smul hcont
  · have hz0 : z.1 = 0 := le_antisymm (le_of_not_gt hpos) hzmem.1
    have hu0 : ContinuousWithinAt (fun _ : ℝ × Torus2 => (0 : E))
        (Icc (0 : ℝ) T ×ˢ univ) z := continuousWithinAt_const
    apply hu0.congr_of_eventuallyEq_of_mem _ hz'
    have hh : ∀ᶠ w : ℝ × Torus2 in 𝓝 z, w.1 < δ :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds (by simpa [hz0] using hδ)
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hwm
    rw [hz _ hwm.1 hw, Pi.zero_apply, smul_zero]

private theorem point_norm_le_of_essSup
    {E : Type*} [NormedAddCommGroup E] {f : Torus2 → E}
    (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M)
    (h : eLpNorm f ⊤ volume ≤ ENNReal.ofReal M) (x : Torus2) :
    ‖f x‖ ≤ M := by
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable] at h
  have hae : ∀ᵐ y ∂volume, ‖f y‖ ≤ M := (enorm_ae_le_eLpNormEssSup f volume).mono fun y hy => by
    rw [← ofReal_norm] at hy
    exact (ENNReal.ofReal_le_ofReal_iff hM).mp (hy.trans h)
  have hd := Measure.dense_of_ae hae
  exact (isClosed_le hf.norm continuous_const).closure_subset_iff.mpr Subset.rfl
    (hd.closure_eq ▸ mem_univ x)

/-- Internal (L8298–8314, L10472–10481). Sum the positive Hölder bounds of the weighted W blocks
and extend their reconstruction continuously by zero at the initial time. -/
theorem xStructure_weighted_reconstruction_holder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {α η b c : ℝ}
    (hb : 0 < b) (hb' : b ≤ 1) (hα : 2 * b < α) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ}
      (W : ℕ → ℝ → Torus2 → E), 0 < T → T ≤ 1 / 128 →
      (∀ j, lowDyadicScale T ≤ d j →
        ∀ t ∈ Ioc (0 : ℝ) T, t < c / (d j) ^ 2 → W j t = 0) →
      solNorm act B T α η W < ⊤ →
      let f := fun t x => if t = 0 then 0 else t ^ (-η / 2) • xStructureReconstruct T W t x
      ContinuousOn (Function.uncurry f) (Icc (0 : ℝ) T ×ˢ univ) ∧
        timeRegLrENorm T b ⊤ f ≤
          ENNReal.ofReal (C * T ^ ((α - 2 * b) / 2)) * solNorm act B T α η W := by
  classical
  have hdiff : 0 < α - 2 * b := sub_pos.mpr hα
  obtain ⟨A, hA, htail⟩ := admissible_dyadic_weight hdiff
  obtain ⟨D, hD, hholder⟩ :=
    exists_timeHolderLrENorm_le_rpow_mul_solBlockNorm (E := E) (𝔤 := 𝔤)
      (α := α) (β := 2 * b) (η := η)
      (by positivity) (by linarith) hc
  refine ⟨2 * (D * A), by positivity, ?_⟩
  intro B T W hT hT' hsupport hW f
  let J := {j : ℕ // lowDyadicScale T ≤ d j}
  let Z := solNorm act B T α η W
  let w (j : J) := (d j.val) ^ (-(α - 2 * b))
  let M (j : J) := D * Z.toReal * w j
  let K := D * A * T ^ ((α - 2 * b) / 2) * Z.toReal
  have hZ : ENNReal.ofReal Z.toReal = Z := ENNReal.ofReal_toReal hW.ne
  have htail' : (∑' j, ENNReal.ofReal (w j)) ≤
      ENNReal.ofReal (A * T ^ ((α - 2 * b) / 2)) := htail hT hT'
  have hsumFin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top htail'
  have hws : Summable w := by
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ w _)] using
      ENNReal.summable_toReal hsumFin
  have hMs : Summable M := hws.mul_left _
  have hwPos (j : J) : 0 ≤ w j := by dsimp [w]; positivity
  have hMPos (j : J) : 0 ≤ M j := by dsimp [M]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hsum : (∑' j, M j) ≤ K := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top htail'
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top),
      ENNReal.toReal_ofReal (by positivity)] at hh
    simp_rw [ENNReal.toReal_ofReal (hwPos _)] at hh
    unfold M K
    rw [tsum_mul_left]
    calc
      _ ≤ D * Z.toReal * (A * T ^ ((α - 2 * b) / 2)) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by ring
  let W₀ (j : J) (t : ℝ) := if t = 0 then (0 : Torus2 → E) else W j t
  let g (j : J) (t : ℝ) (x : Torus2) := t ^ (-η / 2) • W₀ j t x
  have hcut (j : J) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (h : t < c / (d j.val) ^ 2) :
      W₀ j t = 0 := by
    by_cases he : t = 0
    · simp [W₀, he]
    · exact (ite_eq_right he).trans
        (hsupport _ j.property t ⟨lt_of_le_of_ne ht.1 (Ne.symm he), ht.2⟩ h)
  have hposEq (j : J) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) : W₀ j t = W j t :=
    ite_eq_right ht.1.ne'
  have hNorm (j : J) : solBlockNorm act B T α η (d j.val) (W₀ j) ≤ Z := by
    have hb := (solNorm_le_iff (act := act) (B := B) α η W).mp le_rfl j.val j.property
    exact (solBlockNorm_congr_Ioc (act := act) (B := B) α η (d j.val)
      (fun t ht => hposEq j t ht)).le.trans hb
  have hg (j : J) : ContinuousOn (Function.uncurry (g j)) (Icc (0 : ℝ) T ×ˢ univ) := by
    apply continuousOn_weighted_init (by positivity : 0 < c / (d j.val) ^ 2) _ (hcut j)
    exact (isParabolicC10On_of_solBlockNorm_ne_top ((hNorm j).trans_lt hW).ne [] (by decide)).1
  have hreg (j : J) : timeHolderLrENorm T b ⊤ (g j) ≤ ENNReal.ofReal (M j) := by
    have hd : (1 : ℝ) ≤ d j.val := one_le_pow₀ (by norm_num)
    have hh := hholder [] (by decide) act B T (d j.val) (W₀ j) hd (hcut j)
    simp only [show parabolicOrder [] = 0 from rfl, Nat.cast_zero, add_zero,
      show 2 * b / 2 = b by ring,
      spaceTimeDerivativeWord] at hh
    refine hh.trans ((mul_le_mul_right (hNorm j) _).trans ?_)
    have hm : M j = (D * (d j.val) ^ (-α + 2 * b)) * Z.toReal := by
      unfold M w
      rw [show -α + 2 * b = -(α - 2 * b) by ring]
      ring
    conv_rhs => rw [hm, ENNReal.ofReal_mul (by positivity), hZ]
  have hslice (j : J) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : Continuous (g j t) :=
    continuousOn_univ.mp ((hg j).comp (continuous_const.prodMk continuous_id).continuousOn
      fun x _ => ⟨ht, mem_univ x⟩)
  have hpoint (j : J) (z : ℝ × Torus2) (hz : z ∈ Icc (0 : ℝ) T ×ˢ univ) :
      ‖g j z.1 z.2‖ ≤ M j :=
    point_norm_le_of_essSup (hslice j z.1 hz.1) (hMPos j)
      ((le_iSup₂_of_le z.1 hz.1 le_rfl).trans (le_self_add.trans (hreg j))) z.2
  have hsumg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : Torus2) :
      Summable (fun j => g j t x) :=
    hMs.of_norm_bounded (fun j => hpoint j (t, x) ⟨ht, mem_univ x⟩)
  have hidentity (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : Torus2) :
      f t x = ∑' j, g j t x := by
    by_cases h0 : t = 0
    · subst t
      simp [f, g, W₀]
    · have hp : t ∈ Ioc (0 : ℝ) T := ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), ht.2⟩
      have hwa := xStructure_weighted_reconstruction_summable act hT hT'
        (lt_trans (by positivity) hα) W hW hp x
      simpa only [f, h0, ite_false, xStructureReconstruct, g, hposEq _ _ hp] using
        (hwa.of_norm.tsum_const_smul (t ^ (-η / 2))).symm
  have hcont : ContinuousOn (Function.uncurry f) (Icc (0 : ℝ) T ×ˢ univ) :=
    (continuousOn_tsum hg hMs hpoint).congr (fun z hz => hidentity z.1 hz.1 z.2)
  refine ⟨hcont, ?_⟩
  have hfSlice (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : Continuous (f t) :=
    continuousOn_univ.mp (hcont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x _ => ⟨ht, mem_univ x⟩)
  have htOp {v : Torus2 → E} (hv : Continuous v) {C : ℝ} (hle : ∀ x, ‖v x‖ ≤ C) :
      eLpNorm v ⊤ volume ≤ ENNReal.ofReal C := by
    rw [eLpNorm_exponent_top hv.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall hle)
  have hsup : (⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (f t) ⊤ volume) ≤ ENNReal.ofReal K := by
    refine iSup₂_le fun t ht => htOp (hfSlice t ht) fun x => ?_
    rw [hidentity t ht x]
    exact tsum_of_norm_bounded hMs.hasSum (fun j => hpoint j (t, x) ⟨ht, mem_univ x⟩)
      |>.trans hsum
  have hsemi : (⨆ s ∈ Icc (0 : ℝ) T, ⨆ t ∈ Ioc s T,
        eLpNorm (f t - f s) ⊤ volume / ENNReal.ofReal ((t - s) ^ b)) ≤ ENNReal.ofReal K := by
    refine iSup₂_le fun s hs => iSup₂_le fun t ht => ?_
    let h := (t - s) ^ b
    have hpos : 0 < h := Real.rpow_pos_of_pos (sub_pos.mpr ht.1) _
    have ht' : t ∈ Icc (0 : ℝ) T := ⟨hs.1.trans ht.1.le, ht.2⟩
    apply (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hpos).ne')
      (Or.inl ENNReal.ofReal_ne_top)).2
    rw [← ENNReal.ofReal_mul hK]
    refine htOp ((hfSlice t ht').sub (hfSlice s hs)) fun x => ?_
    simp only [Pi.sub_apply, hidentity t ht' x, hidentity s hs x]
    rw [← (hsumg t ht' x).tsum_sub (hsumg s hs x)]
    refine (tsum_of_norm_bounded (hMs.mul_right h).hasSum fun j => ?_).trans ?_
    · apply point_norm_le_of_essSup ((hslice j t ht').sub (hslice j s hs))
        (mul_nonneg (hMPos j) hpos.le) _ x
      rw [ENNReal.ofReal_mul (hMPos j)]
      apply (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hpos).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mp
      let q (s t : ℝ) := eLpNorm (g j t - g j s) ⊤ volume / ENNReal.ofReal ((t - s) ^ b)
      have hq : q s t ≤ ⨆ s ∈ Icc (0 : ℝ) T, ⨆ t ∈ Ioc s T, q s t :=
        (le_iSup₂ (f := fun t _ => q s t) t ht).trans
          (le_iSup₂ (f := fun s _ => ⨆ t ∈ Ioc s T, q s t) s hs)
      exact hq.trans
        (le_add_self.trans (hreg j))
    · rw [tsum_mul_right]
      exact mul_le_mul_of_nonneg_right hsum hpos.le
  simp only [timeRegLrENorm, hb.not_gt, hb.ne', ite_false]
  change timeHolderLrENorm T b ⊤ f ≤ _
  unfold timeHolderLrENorm
  refine (add_le_add hsup hsemi).trans_eq ?_
  rw [← ENNReal.ofReal_add hK hK, ← ENNReal.ofReal_toReal hW.ne,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold K
  ring

private theorem finite_modBlock_solBlock
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤) {ϰ T α : ℝ}
    (g : ℕ → ℝ → Torus2 → Y) (hg : modSolNorm (yAct S) B ϰ T α g < ⊤)
    (j : ℕ) (hj : lowDyadicScale T ≤ d j) :
    solBlockNorm (yAct S) B T α 0 (d j) (g j) < ⊤ :=
  le_self_add.trans_lt (((modSolNorm_le_iff (act := yAct S) (B := B) ϰ α g).mp le_rfl j hj)
    |>.trans_lt hg)

private theorem continuousOn_block_covD
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤) {T M α : ℝ}
    (u : ℝ → Torus2 → Y) (hu : solBlockNorm (yAct S) B T α 0 M u < ⊤) (i : Fin 2) :
    ContinuousOn (fun z : ℝ × Torus2 => covD (yAct S) (B z.1) i (u z.1) z.2)
      (Ioc (0 : ℝ) T ×ˢ univ) :=
  (isParabolicC10On_of_solBlockNorm_ne_top hu.ne [some i] (by change 1 ≤ 10; decide)).1

private theorem norm_block_covD_le
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤) {T M α : ℝ}
    (hM : 0 < M) (u : ℝ → Torus2 → Y) (hu : solBlockNorm (yAct S) B T α 0 M u < ⊤)
    (i : Fin 2) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
    ‖covD (yAct S) (B t) i (u t) x‖ ≤
      M ^ (-α + 1) * (solBlockNorm (yAct S) B T α 0 M u).toReal := by
  have h := enorm_weightedWord_le_solBlockNorm (act := yAct S) (B := B) (α := α)
    (η := 0) (f := u) (w := [some i]) hM (by change 1 ≤ 10; decide) ht x
  have htop := ENNReal.mul_ne_top (a := ENNReal.ofReal (M ^ (-α + 1)))
    ENNReal.ofReal_ne_top hu.ne
  have h' := ENNReal.toReal_mono htop (by
    simpa only [schauderWeightedField, neg_zero, zero_div, Real.rpow_zero, one_smul,
      spaceTimeDerivativeWord, show parabolicOrder [some i] = 1 from rfl, Nat.cast_one] using h)
  simpa only [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (Real.rpow_nonneg hM.le _)] using h'

section Estimate

variable (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
  (KF K0 : OperatorKernel (NoiseSpace 𝔤 V))
  (χ ρ : ℝ → ℝ) (ϰ T : ℝ) (m : ℕ) (input : EnhancedAnsatz 𝔤 V)
  (Q : NoiseSpace 𝔤 V →ₗ[ℝ] NoiseSpace 𝔤 V →ₗ[ℝ] NoiseSpace 𝔤 V)
  (i l : Fin 2) (W : ℕ → ℝ → Torus2 → NoiseSpace 𝔤 V)

local notation "D" => makeEnhancedData S B ϰ T K0 χ ρ m input
local notation "g" => EnhancedAnsatz.linear (EnhancedData.ansatz D)
local notation "G" => xStructureLinearSum T (m + 1) g
local notation "F" => xStructureLowSource S B T (thetaOf ϰ) (m + 1) Q i W g
local notation "Wsum" => xStructureReconstruct T W
local notation "Res" => ParacontrolledResonantPairs T (thetaOf ϰ)
local notation "X" => enhancedDataSize S B ϰ T D
local notation "η₁" => (-1 + reg1Of ϰ - kappaOf ϰ)
local notation "Z" => solNorm (yAct S) B T (1 - reg1Of ϰ) η₁ W
local notation "dg" => (fun (k : ℕ) (t : ℝ) (x : Torus2) => covD (yAct S) (B t) l (g k t) x)
local notation "Xerr" => paracontrolledStructureError S B KF K0 χ Q i Wsum G F
local notation "para" => EnhancedData.paracontrolled D i l
local notation "p₁" => paracontrolledResonantTensor T (thetaOf ϰ) Xerr dg

include S B K0 χ ρ ϰ T m input i l in
/-- Internal (L9303–9309, L10472–10478). Produce continuity and a qualitative uniform bound
for the negative temporal factor from the capped data and per-scale curvature-free outputs. -/
theorem paracontrolled_para_regular
    (hθ : thetaOf ϰ ≤ 1 / 2) (hD : X < ⊤)
    (hout : ∀ j ≤ 2 * (m + 1), lowDyadicScale T ≤ d j →
      solBlockNorm (yAct S) B T 2 0 (d j) (dyadicDuhamel K0 χ (d j) G) < ⊤) :
    ContinuousOn (Function.uncurry para) (Ioc (0 : ℝ) T ×ˢ univ) ∧
      ∃ U : ℝ, ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, ‖para t x‖ ≤ U := by
  classical
  let L := paracontrolledResonantFinset T (thetaOf ϰ) (m + 1)
  let u := fun j t x => covD (yAct S) (B t) i (dyadicDuhamel K0 χ (d j) G t) x
  let k : ℝ := if i = l then (sigmaSq ρ (((2 : ℝ) ^ m)⁻¹) + cRho ρ (((2 : ℝ) ^ m)⁻¹)) / 4 else 0
  have hcap (j : ℕ) (hj : m + 1 < j) : dg j = 0 := by
    rw [(makeEnhancedData_linear_cap S B ϰ T K0 χ ρ m input).1]
    funext t x
    simp [xStructureCappedBlocks, hj.not_ge, covD, torusPartial]
  have hs (t : ℝ) (x : Torus2) :
      para t x = (∑ v ∈ L, u v.1.1 t x ⊗ₜ[ℝ] dg v.1.2 t x) -
        k • noiseCovarianceTensor 𝔤 V := by
    change paracontrolledResonantTensor T (thetaOf ϰ) u dg t x -
      k • noiseCovarianceTensor 𝔤 V = _
    rw [paracontrolledResonantTensor_eq_sum T (thetaOf ϰ) hθ u dg hcap]
  have hd := (enhancedDataSize_linear_and_para_le S B ϰ T D i l).1.trans_lt hD
  have hleft (v : Res) (hv : v ∈ L) :
      solBlockNorm (yAct S) B T 2 0 (d v.1.1) (dyadicDuhamel K0 χ (d v.1.1) G) < ⊤ := by
    have hj : v.1.1 < 2 * (m + 1) + 1 := by
      have h : v.1.1 < 2 * (m + 1) + 1 ∧ v.1.2 < m + 1 + 1 := by
        simpa [L, paracontrolledResonantFinset] using hv
      exact h.1
    exact hout v.1.1 (Nat.le_of_lt_succ hj) v.property.1
  have hright (v : Res) :=
    finite_modBlock_solBlock S B g hd v.1.2 v.property.2.1
  constructor
  · change ContinuousOn (fun z : ℝ × Torus2 => para z.1 z.2) _
    simp_rw [hs]
    refine (continuousOn_finsetSum L fun v hv => ?_).sub continuousOn_const
    exact TensorProduct.continuous_tmul.comp_continuousOn
      ((continuousOn_block_covD S B _ (hleft v hv) i).prodMk
        (continuousOn_block_covD S B _ (hright v) l))
  · let majorant (v : Res) :=
      (d v.1.1) ^ (-(2 : ℝ) + 1) *
          (solBlockNorm (yAct S) B T 2 0 (d v.1.1) (dyadicDuhamel K0 χ (d v.1.1) G)).toReal *
        ((d v.1.2) ^ (-(-kappaOf ϰ) + 1) *
          (solBlockNorm (yAct S) B T (-kappaOf ϰ) 0 (d v.1.2) (g v.1.2)).toReal)
    refine ⟨(∑ v ∈ L, majorant v) + ‖k • noiseCovarianceTensor 𝔤 V‖, fun t ht x => ?_⟩
    rw [hs]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sum_le _ _).trans ?_) le_rfl)
    refine Finset.sum_le_sum fun v hv => ?_
    rw [TensorProduct.norm_tmul]
    exact mul_le_mul (norm_block_covD_le S B (by positivity) _ (hleft v hv) i ht x)
      (norm_block_covD_le S B (by positivity) _ (hright v) l ht x) (norm_nonneg _) (by
        dsimp only [majorant]
        positivity)

include S B KF K0 χ ρ ϰ T m input Q i l W in
/-- Internal (L10435–10452). Genuine capped output regularity and weighted W reconstruction
give positive-cylinder continuity of the first tensor term. -/
theorem paracontrolled_p1_continuous_of_rows
    (hθ : thetaOf ϰ ≤ 1 / 2) (hD : X < ⊤)
    (hW : ContinuousOn (Function.uncurry Wsum) (Ioc (0 : ℝ) T ×ˢ univ))
    (hout : ∀ j ≤ 2 * (m + 1), lowDyadicScale T ≤ d j →
      solBlockNorm (yAct S) B T 2 0 (d j) (dyadicDuhamel KF χ (d j) F) < ⊤ ∧
        solBlockNorm (yAct S) B T 2 0 (d j) (dyadicDuhamel K0 χ (d j) G) < ⊤) :
    ContinuousOn (Function.uncurry p₁) (Ioc (0 : ℝ) T ×ˢ univ) := by
  classical
  have hcap (j : ℕ) (hj : m + 1 < j) : dg j = 0 := by
    rw [(makeEnhancedData_linear_cap S B ϰ T K0 χ ρ m input).1]
    funext t x
    simp [xStructureCappedBlocks, hj.not_ge, covD, torusPartial]
  let L := paracontrolledResonantFinset T (thetaOf ϰ) (m + 1)
  change ContinuousOn (fun z : ℝ × Torus2 => p₁ z.1 z.2) _
  simp_rw [paracontrolledResonantTensor_eq_sum T (thetaOf ϰ) hθ Xerr dg hcap]
  refine continuousOn_finsetSum L fun v hv => ?_
  have hj : v.1.1 ≤ 2 * (m + 1) := by
    have hh : v.1.1 < 2 * (m + 1) + 1 ∧ v.1.2 < m + 1 + 1 := by
      simpa [L, paracontrolledResonantFinset] using hv
    exact Nat.le_of_lt_succ hh.1
  obtain ⟨hF, hG⟩ := hout _ hj v.property.1
  have hfirst := (isParabolicC10On_of_solBlockNorm_ne_top hF.ne [] (by decide)).1
  have hsecond := continuousOn_block_covD S B _ hG i
  have hd := (enhancedDataSize_linear_and_para_le S B ϰ T D i l).1.trans_lt hD
  have hright := continuousOn_block_covD S B _
    (finite_modBlock_solBlock S B g hd v.1.2 v.property.2.1) l
  have hcomm := (Q.toContinuousBilinearMap.continuous.comp_continuousOn hW).clm_apply hsecond
  exact TensorProduct.continuous_tmul.comp_continuousOn
    (hfirst.sub hcomm |>.prodMk hright)

end Estimate

end YangMillsGlobal.Proofs

end
