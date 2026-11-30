/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffPowerThree

import YangMillsGlobal.Stochastic.CutoffVarianceDefectTwo
import YangMillsGlobal.Stochastic.CutoffLinearMultiplier
import YangMillsGlobal.Stochastic.CylindricalKernelChaining
import YangMillsGlobal.LocalTheory.SolutionNorms
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Cutoff control for the cubic variance correction -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal TensorProduct Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

private theorem cubic_tsum_min_geometric {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    ∃ K > (0 : ℝ), ∀ {T : ℝ}, 0 < T → T ≤ 1 → ∀ {A B : ℝ}, 0 ≤ B → B ≤ A →
      ∑' j : ℕ, ENNReal.ofReal (min A (B * T⁻¹ * q ^ j)) ≤
        ENNReal.ofReal (K * A * (1 + |Real.log T|)) := by
  let d := -Real.log q
  have hd : 0 < d := neg_pos.mpr (Real.log_neg hq hq₁)
  let K := 1 + d⁻¹ + (1 - q)⁻¹
  have hgeom : 0 < (1 - q)⁻¹ := inv_pos.mpr (sub_pos.mpr hq₁)
  refine ⟨K, by dsimp only [K]; positivity, ?_⟩
  intro T hT hT₁ A B hB hBA
  have hA : 0 ≤ A := hB.trans hBA
  let L := -Real.log T
  have hL : 0 ≤ L := neg_nonneg.mpr (Real.log_nonpos hT.le hT₁)
  let N := ⌈L / d⌉₊
  have hN : (N : ℝ) < L / d + 1 := Nat.ceil_lt_add_one (div_nonneg hL hd.le)
  have hqN : q ^ N ≤ T := by
    have h := (div_le_iff₀ hd).1 (Nat.le_ceil (L / d))
    change L ≤ (N : ℝ) * d at h
    have hlog : Real.log (q ^ N) ≤ Real.log T := by
      rw [Real.log_pow]
      dsimp only [L, d] at h
      linarith
    exact (Real.log_le_log_iff (pow_pos hq _) hT).1 hlog
  let f (j : ℕ) := min A (B * T⁻¹ * q ^ j)
  have hf (j : ℕ) : 0 ≤ f j := le_min hA (by positivity)
  have hs : Summable f :=
    ((summable_geometric_of_lt_one hq.le hq₁).mul_left (B * T⁻¹)).of_nonneg_of_le hf
      (fun j => min_le_right _ _)
  have hTail (j : ℕ) : f (j + N) ≤ B * q ^ j := by
    refine (min_le_right _ _).trans ?_
    have hh : T⁻¹ * q ^ N ≤ 1 :=
      (mul_le_mul_of_nonneg_left hqN (inv_nonneg.mpr hT.le)).trans_eq (inv_mul_cancel₀ hT.ne')
    rw [pow_add, show B * T⁻¹ * (q ^ j * q ^ N) = (B * q ^ j) * (T⁻¹ * q ^ N) by ring]
    exact mul_le_of_le_one_right (by positivity) hh
  have hShift : Summable (fun j => f (j + N)) := (summable_nat_add_iff N).2 hs
  have hSeries := (summable_geometric_of_lt_one hq.le hq₁).mul_left B
  have hSum : ∑' j, f j ≤ K * A * (1 + |Real.log T|) := by
    rw [← hs.sum_add_tsum_nat_add N, abs_of_nonpos (Real.log_nonpos hT.le hT₁)]
    calc
      _ ≤ (N : ℝ) * A + B * (1 - q)⁻¹ := by
        apply add_le_add
        · simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
            (Finset.sum_le_sum (s := Finset.range N) fun j _ => min_le_left A (B * T⁻¹ * q ^ j))
        · simpa only [tsum_mul_left, tsum_geometric_of_lt_one hq.le hq₁] using
            hShift.tsum_le_tsum hTail hSeries
      _ ≤ (L / d + 1) * A + A * (1 - q)⁻¹ :=
        add_le_add (mul_le_mul_of_nonneg_right hN.le hA)
          (mul_le_mul_of_nonneg_right hBA hgeom.le)
      _ ≤ K * A * (1 + L) := by
        apply sub_nonneg.mp
        rw [show K * A * (1 + L) - ((L / d + 1) * A + A * (1 - q)⁻¹) =
            A * d⁻¹ + A * L + A * L * (1 - q)⁻¹ by dsimp only [K]; ring]
        positivity
  change ∑' j, ENNReal.ofReal (f j) ≤ _
  rw [← ENNReal.ofReal_tsum_of_nonneg hf hs]
  exact ENNReal.ofReal_le_ofReal hSum

private theorem cubic_log_time_le {T η : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1) (hη : 0 < η) :
    1 + |Real.log T| ≤ (1 + η⁻¹) * T ^ (-η) := by
  let L := -Real.log T
  have hL : 0 ≤ L := neg_nonneg.2 (Real.log_nonpos hT.le hT₁)
  have hE : T ^ (-η) = Real.exp (η * L) := by
    rw [Real.rpow_def_of_pos hT]
    dsimp only [L]
    congr 1
    ring
  have hEL := Real.add_one_le_exp (η * L)
  rw [abs_of_nonpos (Real.log_nonpos hT.le hT₁), hE]
  change 1 + L ≤ _
  calc
    _ ≤ 1 + η⁻¹ * Real.exp (η * L) := by
      gcongr
      have h := mul_le_mul_of_nonneg_left (show η * L ≤ Real.exp (η * L) by linarith)
        (inv_nonneg.mpr hη.le)
      simpa only [← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul] using h
    _ ≤ _ := by
      rw [add_mul, one_mul]
      exact add_le_add_left (show 1 ≤ Real.exp (η * L) by linarith [mul_nonneg hη.le hL]) _

private theorem cubic_loss_comparison {ϰ : ℝ} (hϰ : 0 < ϰ) (hϰ₁ : ϰ < 1 / 2) :
    0 < lambda1Of ϰ / 2 ∧ 3 * deltaLossOf ϰ + lambda1Of ϰ / 2 ≤ 3 * lambda1Of ϰ / 2 := by
  have hϰ₂ : ϰ ≤ 1 := by linarith
  have hpow := pow_le_pow_of_le_one hϰ.le hϰ₂ (show (4 : ℕ) ≤ 256 by decide)
  have hsq : ϰ ^ 2 ≤ 1 / 4 := by nlinarith
  have hfour : ϰ ^ 4 ≤ ϰ ^ 2 / 4 := by
    nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg ϰ)]
  have hd : deltaLossOf ϰ ≤ lambda1Of ϰ / 4 := hpow.trans hfour
  have hlam : 0 < lambda1Of ϰ := pow_pos hϰ _
  exact ⟨by positivity, by linarith only [hd, hlam]⟩

private theorem cubic_eps_rpow (b : ℝ) (j : ℕ) :
    ((((2 : ℝ) ^ j)⁻¹) ^ b) = (((2 : ℝ)⁻¹) ^ b) ^ j := by
  rw [← inv_pow, ← Real.rpow_natCast_mul (by positivity), mul_comm,
    Real.rpow_mul_natCast (by positivity)]

section Telescope

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem cubicDefect_eLpNorm_tsum_le {P : Measure Ω} {p : ℝ} (hp : 1 ≤ p)
    (U : ℕ → Ω → ℝ≥0∞) (B : ℕ → ℝ≥0∞) (hU : ∀ j, AEMeasurable (U j) P)
    (hB : ∀ j, eLpNorm (U j) (ENNReal.ofReal p) P ≤ B j) :
    eLpNorm (fun ω => ∑' j, U j ω) (ENNReal.ofReal p) P ≤ ∑' j, B j := by
  let V (n : ℕ) := (hU n).mk (U n)
  have hEq (n : ℕ) : U n =ᵐ[P] V n := (hU n).ae_eq_mk
  rw [eLpNorm_congr_ae (f := fun ω => ∑' j, U j ω) (g := fun ω => ∑' j, V j ω)
    ((ae_all_iff.2 hEq).mono fun _ h => tsum_congr h)]
  have h := eLpNorm_tsum_weighted_iSup_ennreal_le (ι := fun _ => Unit)
    (D := fun n _ => V n) (fun n _ => (hU n).measurable_mk)
    hp (fun _ => 1) B (fun _ => ENNReal.one_ne_top) (fun n _ =>
      (eLpNorm_congr_ae (hEq n).symm).le.trans (hB n))
  simpa only [iSup_unique, one_mul, Fintype.card_unit, Nat.cast_one, ENNReal.one_rpow] using h

private theorem cubicDefect_ae_tsum_lt_top {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → Ω → ℝ≥0∞} {B : ℕ → ℝ≥0∞} (hU : ∀ j, AEMeasurable (U j) P)
    (hB : ∀ j, eLpNorm (U j) (ENNReal.ofReal 2) P ≤ B j) (hSum : ∑' j, B j < ⊤) :
    ∀ᵐ ω ∂P, ∑' j, U j ω < ⊤ := by
  let V (ω : Ω) := ∑' j, U j ω
  have hV : AEMeasurable V P := AEMeasurable.tsum hU
  have h₁ := eLpNorm_le_eLpNorm_of_exponent_le (μ := P) (f := V)
    (by norm_num : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2)
  rw [eLpNorm_one_eq_lintegral_enorm hV.aestronglyMeasurable] at h₁
  simp only [enorm_eq_self] at h₁
  exact ae_lt_top' hV ((h₁.trans (cubicDefect_eLpNorm_tsum_le (by norm_num) U B hU hB))
    |>.trans_lt hSum).ne

variable {A : Type*} [AddCommGroup A]

private theorem cubicDefect_sum_norm_le (N : A → ℝ≥0∞) (hZero : N 0 = 0)
    (hAdd : ∀ u v, N (u + v) ≤ N u + N v) (s : Finset ℕ) (f : ℕ → A) :
    N (∑ j ∈ s, f j) ≤ ∑ j ∈ s, N (f j) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, hZero, le_refl]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hAdd _ _).trans (add_le_add_right ih _)

private theorem cubicDefect_sum_compl_le (s b : Finset ℕ) (U : ℕ → ℝ≥0∞) :
    ∑ j ∈ s \ b, U j ≤ ∑' j : {j // j ∉ b}, U j := by
  let S := ({j | j ∉ b} : Set ℕ)
  change _ ≤ ∑' j : S, U j
  rw [tsum_subtype S U, tsum_eq_iSup_sum]
  refine le_iSup_of_le (s \ b) (Finset.sum_le_sum fun j hj => ?_)
  rw [indicator_of_mem (show j ∈ S from (Finset.mem_sdiff.1 hj).2)]

private theorem cubicDefect_prefix_cauchy (N : A → ℝ≥0∞) (hZero : N 0 = 0)
    (hAdd : ∀ u v, N (u + v) ≤ N u + N v) (hSub : ∀ u v, N (u - v) ≤ N u + N v)
    (X : ℕ → ℕ → A) (U : ℕ → ℝ≥0∞) (hU : ∑' j, U j < ⊤)
    (hBound : ∀ j m, N (X j m) ≤ U j)
    (hCauchy : ∀ j, Tendsto (fun mn : ℕ × ℕ => N (X j mn.1 - X j mn.2)) atTop (𝓝 0))
    (k : ℕ → ℕ) (hk : ∀ m, m ≤ k m) :
    Tendsto (fun mn : ℕ × ℕ =>
      N ((∑ j ∈ Finset.range (k mn.1), X j mn.1) - ∑ j ∈ Finset.range (k mn.2), X j mn.2))
      atTop (𝓝 0) := by
  have hTail := ENNReal.tendsto_tsum_compl_atTop_zero (f := U) hU.ne
  have hTail₂ := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞)) hTail (Or.inr (by norm_num))
  rw [mul_zero] at hTail₂
  apply tendsto_order.2
  refine ⟨fun ε hε => (not_lt_of_ge zero_le hε).elim, fun ε hε => ?_⟩
  obtain ⟨b, hb⟩ := ((tendsto_order.1 hTail₂).2 ε hε).exists
  let tail : ℝ≥0∞ := ∑' j : {j // j ∉ b}, U j
  have hFin : Tendsto (fun mn : ℕ × ℕ => ∑ j ∈ b, N (X j mn.1 - X j mn.2)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum b (fun j _ => hCauchy j)
  have hEv := (tendsto_order.1
    (hFin.add (tendsto_const_nhds (x := 2 * tail)))).2 ε (by simpa only [zero_add] using hb)
  let M := b.sup id + 1
  filter_upwards [hEv, eventually_ge_atTop (M, M)] with mn hmn hM
  have hIncl (m : ℕ) (hm : M ≤ m) : b ⊆ Finset.range (k m) := fun j hj =>
    Finset.mem_range.2 ((Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)).trans_le
      (hm.trans (hk m)))
  let s := Finset.range (k mn.1)
  let t := Finset.range (k mn.2)
  have he : (∑ j ∈ s, X j mn.1) - ∑ j ∈ t, X j mn.2 =
      (∑ j ∈ b, (X j mn.1 - X j mn.2)) +
        ((∑ j ∈ s \ b, X j mn.1) - ∑ j ∈ t \ b, X j mn.2) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_sdiff (hIncl mn.1 hM.1),
      ← Finset.sum_sdiff (hIncl mn.2 hM.2)]
    abel
  change N ((∑ j ∈ s, X j mn.1) - ∑ j ∈ t, X j mn.2) < ε
  rw [he]
  have hB (u : Finset ℕ) (m : ℕ) : N (∑ j ∈ u \ b, X j m) ≤ tail :=
    (cubicDefect_sum_norm_le N hZero hAdd _ _).trans
      ((Finset.sum_le_sum fun j _ => hBound j m).trans (cubicDefect_sum_compl_le u b U))
  exact ((hAdd _ _).trans (add_le_add (cubicDefect_sum_norm_le N hZero hAdd _ _)
    ((hSub _ _).trans ((add_le_add (hB s mn.1) (hB t mn.2)).trans_eq (two_mul tail).symm))))
      |>.trans_lt hmn

private theorem cubicDefect_cauchy_of_adjacent (N : A → ℝ≥0∞) (hZero : N 0 = 0)
    (hAdd : ∀ u v, N (u + v) ≤ N u + N v) (hSub : ∀ u v, N (u - v) ≤ N u + N v)
    (F : ℕ → A) (hSum : ∑' j, N (F (j + 1) - F j) < ⊤) :
    Tendsto (fun mn : ℕ × ℕ => N (F mn.1 - F mn.2)) atTop (𝓝 0) := by
  have hTel (n : ℕ) : ∑ j ∈ Finset.range n, (F (j + 1) - F j) = F n - F 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; abel
  have h := cubicDefect_prefix_cauchy N hZero hAdd hSub
    (fun j _ => F (j + 1) - F j) (fun j => N (F (j + 1) - F j)) hSum
    (fun _ _ => le_rfl) (fun _ => by simpa only [sub_self, hZero] using tendsto_const_nhds)
    id (fun _ => le_rfl)
  simpa only [id_eq, hTel, sub_sub_sub_cancel_right] using h

private theorem cubicDefect_telescope {P : Measure Ω} [IsProbabilityMeasure P]
    (N : A → ℝ≥0∞) (hZero : N 0 = 0)
    (hAdd : ∀ u v, N (u + v) ≤ N u + N v) (hSub : ∀ u v, N (u - v) ≤ N u + N v)
    (X : ℕ → Ω → ℕ → A) (w : ℕ → ℝ≥0∞) (hw : ∑' j, w j < ⊤)
    (L : ℝ → ℝ≥0∞) (hL : L 2 < ⊤)
    (hSup : ∀ j, AEMeasurable (fun ω => ⨆ m, N (X j ω m)) P)
    (hMom : ∀ j p, 2 ≤ p →
      eLpNorm (fun ω => ⨆ m, N (X j ω m)) (ENNReal.ofReal p) P ≤ L p * w j)
    (hFix : ∀ j, ∀ᵐ ω ∂P,
      Tendsto (fun mn : ℕ × ℕ => N (X j ω mn.1 - X j ω mn.2)) atTop (𝓝 0))
    (Y : Ω → ℕ → A) (hY : ∀ ω m, Y ω m = ∑ j ∈ Finset.range (m + 1), X j ω m)
    (hMeas : ∀ m, AEMeasurable (fun ω => N (Y ω m)) P) :
    (∀ p : ℝ, 2 ≤ p →
      eLpNorm (fun ω => ⨆ m, N (Y ω m)) (ENNReal.ofReal p) P ≤ L p * ∑' j, w j) ∧
    ∀ᵐ ω ∂P, Tendsto (fun mn : ℕ × ℕ => N (Y ω mn.1 - Y ω mn.2)) atTop (𝓝 0) := by
  let U (j : ℕ) (ω : Ω) := ⨆ m, N (X j ω m)
  have hU (j m : ℕ) (ω : Ω) : N (X j ω m) ≤ U j ω := le_iSup (fun k => N (X j ω k)) m
  constructor
  · intro p hp
    have hDom (ω : Ω) : (⨆ m, N (Y ω m)) ≤ ∑' j, U j ω := by
      refine iSup_le fun m => ?_
      rw [hY]
      exact (cubicDefect_sum_norm_le N hZero hAdd _ _).trans
        ((Finset.sum_le_sum fun j _ => hU j m ω).trans (sum_le_tsum _))
    refine (eLpNorm_mono_enorm (g := fun ω => ∑' j, U j ω)
      (AEMeasurable.iSup hMeas).aestronglyMeasurable
      (fun ω => by simpa only [enorm_eq_self] using hDom ω)).trans ?_
    exact (cubicDefect_eLpNorm_tsum_le (by linarith) U (fun j => L p * w j) hSup
      (fun j => hMom j p hp)).trans_eq ENNReal.tsum_mul_left
  · have hFin := cubicDefect_ae_tsum_lt_top hSup (fun j => hMom j 2 le_rfl) (by
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_lt_top hL hw)
    filter_upwards [hFin, ae_all_iff.2 hFix] with ω hω hF
    simpa only [hY] using cubicDefect_prefix_cauchy N hZero hAdd hSub
      (fun j m => X j ω m) (fun j => U j ω) hω (fun j m => hU j m ω) hF
      (fun m => m + 1) (fun m => Nat.le_succ m)

end Telescope

section MixedNorm

private noncomputable def cubicDefect_mixedNorm {E : Type*} [NormedAddCommGroup E]
    (T q : ℝ) (f : ℝ → Torus2 → E) : ℝ≥0∞ :=
  eLpNorm (fun t => eLpNorm (f t) ⊤ volume) (ENNReal.ofReal q) (volume.restrict (Icc 0 T))

private theorem cubicDefect_mixedNorm_map_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {T q : ℝ} {f : ℝ → Torus2 → E}
    (hf : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Icc 0 T)).prod (volume : Measure Torus2))) :
    cubicDefect_mixedNorm T q (fun t x => L (f t x)) ≤ ‖L‖ₑ * cubicDefect_mixedNorm T q f := by
  let g (t : ℝ) (x : Torus2) := L (f t x)
  have hg : AEStronglyMeasurable (Function.uncurry g)
      ((volume.restrict (Icc 0 T)).prod (volume : Measure Torus2)) :=
    L.continuous.comp_aestronglyMeasurable hf
  unfold cubicDefect_mixedNorm
  calc
    _ ≤ eLpNorm (fun t => ‖L‖ₑ * eLpNorm (f t) ⊤ volume) (ENNReal.ofReal q)
        (volume.restrict (Icc 0 T)) := by
      apply eLpNorm_mono_enorm_ae (aestronglyMeasurable_cutoffVariance_spatialNorm hg)
      filter_upwards [hg.prodMk_left, hf.prodMk_left] with t ht ht'
      change AEStronglyMeasurable (g t) volume at ht
      change AEStronglyMeasurable (f t) volume at ht'
      simp only [enorm_eq_self, eLpNorm_exponent_top ht, eLpNorm_exponent_top ht']
      exact eLpNormEssSup_le_nnreal_smul_eLpNormEssSup_of_ae_le_mul'
        (f := g t) (g := f t) (c := ‖L‖ₑ) (μ := volume) (ae_of_all _ fun x => by
          rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg L)]
          exact ENNReal.ofReal_le_ofReal (L.le_opNorm (f t x)))
    _ = _ := eLpNorm_const_mul_ennreal (aestronglyMeasurable_cutoffVariance_spatialNorm hf)

private theorem cubicDefect_mixedControl_map
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {T q A B b : ℝ} {f : ℕ → ℝ → Torus2 → E}
    (hf : MixedNormControl T q f A B b) :
    MixedNormControl T q (fun m t x => L (f m t x)) (‖L‖ * A) (‖L‖ * B) b := by
  refine ⟨fun m => L.continuous.comp_aestronglyMeasurable (hf.1 m), iSup_le fun m => ?_,
    fun m n => ?_⟩
  · change cubicDefect_mixedNorm T q (fun t x => L (f m t x)) ≤ _
    rw [ENNReal.ofReal_mul (norm_nonneg L), ofReal_norm]
    exact (cubicDefect_mixedNorm_map_le L (hf.1 m)).trans <|
      mul_le_mul_right ((le_iSup (cubicDefect_mixedNorm T q ∘ f) m).trans hf.2.1) _
  · let g (j : ℕ) (t : ℝ) (x : Torus2) := L (f j t x)
    have he : g m - g n = fun t x => L ((f m - f n) t x) := by
      funext t x
      exact (map_sub L _ _).symm
    change cubicDefect_mixedNorm T q (g m - g n) ≤ _
    rw [he, mul_assoc, ENNReal.ofReal_mul (norm_nonneg L), ofReal_norm]
    exact (cubicDefect_mixedNorm_map_le L (T := T) (q := q) (f := f m - f n)
      ((hf.1 m).sub (hf.1 n))).trans
      (mul_le_mul_right (hf.2.2 m n) _)

private def cubicDefect_increment {G : Type*} [Sub G] (f : ℕ → G) : ℕ → G
  | 0 => f 0
  | j + 1 => f (j + 1) - f j

private theorem cubicDefect_sum_increment {G : Type*} [AddCommGroup G] (f : ℕ → G) (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), cubicDefect_increment f j) = f m := by
  induction m with
  | zero => simp [cubicDefect_increment]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [cubicDefect_increment]
    abel

private theorem cubicDefect_increment_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T q A B b : ℝ}
    {f : ℕ → ℝ → Torus2 → E} (hq : 1 ≤ q) (hA : 0 ≤ A)
    (hf : MixedNormControl T q f A B b) :
    let w : ℕ → ℝ≥0∞ := fun
      | 0 => ENNReal.ofReal A
      | j + 1 => ENNReal.ofReal (min (2 * A) (B * (((2 : ℝ)⁻¹) ^ b) ^ j))
    ∀ j, AEStronglyMeasurable (Function.uncurry (cubicDefect_increment f j))
      ((volume.restrict (Icc 0 T)).prod (volume : Measure Torus2)) ∧
        cubicDefect_mixedNorm T q (cubicDefect_increment f j) ≤ w j := by
  intro w j
  have hnorm (m : ℕ) : cubicDefect_mixedNorm T q (f m) ≤ ENNReal.ofReal A :=
    (le_iSup (cubicDefect_mixedNorm T q ∘ f) m).trans hf.2.1
  cases j with
  | zero => exact ⟨hf.1 0, hnorm 0⟩
  | succ j =>
    refine ⟨(hf.1 (j + 1)).sub (hf.1 j), ?_⟩
    change cubicDefect_mixedNorm T q (f (j + 1) - f j) ≤ _
    have hNeg : cubicDefect_mixedNorm T q (-f j) = cubicDefect_mixedNorm T q (f j) := by
      unfold cubicDefect_mixedNorm
      simp only [Pi.neg_apply, eLpNorm_neg]
    have hTwo : cubicDefect_mixedNorm T q (f (j + 1) - f j) ≤ ENNReal.ofReal (2 * A) := by
      rw [sub_eq_add_neg, two_mul, ENNReal.ofReal_add hA hA]
      refine (cutoffVariance_mixedNorm_add_le (T := T) (f := f (j + 1)) (g := -f j)
        hq (hf.1 (j + 1)) (hf.1 j).neg).trans ?_
      exact add_le_add (hnorm (j + 1)) (hNeg.le.trans (hnorm j))
    have hRate := hf.2.2 (j + 1) j
    rw [min_eq_right (Nat.le_succ j), cubic_eps_rpow] at hRate
    change cubicDefect_mixedNorm T q (f (j + 1) - f j) ≤ _ at hRate
    change _ ≤ ENNReal.ofReal (min (2 * A) (B * (((2 : ℝ)⁻¹) ^ b) ^ j))
    rcases le_total (2 * A) (B * (((2 : ℝ)⁻¹) ^ b) ^ j) with h | h
    · simpa only [min_eq_left h] using hTwo
    · simpa only [min_eq_right h] using hRate

private theorem cubicDefect_sum_increment_weights {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    ∃ K > (0 : ℝ), ∀ {T δ D : ℝ}, 0 < T → T ≤ 1 → 0 ≤ δ → 0 ≤ D →
      let w : ℕ → ℝ≥0∞ := fun
        | 0 => ENNReal.ofReal (D * T ^ (-2 * δ))
        | j + 1 => ENNReal.ofReal (min (2 * (D * T ^ (-2 * δ))) (D * T⁻¹ * q ^ j))
      ∑' j, w j ≤ ENNReal.ofReal (K * D * T ^ (-2 * δ) * (1 + |Real.log T|)) := by
  obtain ⟨C, hC, hSum⟩ := cubic_tsum_min_geometric hq hq₁
  refine ⟨1 + 2 * C, by positivity, ?_⟩
  intro T δ D hT hT₁ hδ hD w
  have hScale : 1 ≤ T ^ (-2 * δ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hT hT₁
    (by linarith)
  have hD' : D ≤ 2 * (D * T ^ (-2 * δ)) := by
    calc
      D ≤ D * T ^ (-2 * δ) := le_mul_of_one_le_right hD hScale
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  refine (add_le_add le_rfl (hSum hT hT₁ hD hD')).trans ?_
  change ENNReal.ofReal (D * T ^ (-2 * δ)) +
    ENNReal.ofReal (C * (2 * (D * T ^ (-2 * δ))) * (1 + |Real.log T|)) ≤ _
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h := mul_nonneg (show 0 ≤ D * T ^ (-2 * δ) by positivity) (abs_nonneg (Real.log T))
  linarith only [h, show (1 + 2 * C) * D * T ^ (-2 * δ) * (1 + |Real.log T|) -
    (D * T ^ (-2 * δ) + C * (2 * (D * T ^ (-2 * δ))) * (1 + |Real.log T|)) =
    (D * T ^ (-2 * δ)) * |Real.log T| by ring]

end MixedNorm

private theorem cubicDefect_time_budget {T ϰ A D p : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1)
    (hϰ : 0 < ϰ) (hϰ₁ : ϰ < 1 / 2) (hA : 0 ≤ A) (hD : 0 ≤ D) :
    ENNReal.ofReal (A * T ^ (-deltaLossOf ϰ) * Real.sqrt p) *
      ENNReal.ofReal (D * T ^ (-2 * deltaLossOf ϰ) * (1 + |Real.log T|)) ≤
        ENNReal.ofReal
          (rawScale T ϰ (A * D * (1 + (lambda1Of ϰ / 2)⁻¹) + 1) 3 * p ^ (1 / 2 : ℝ)) := by
  let η := lambda1Of ϰ / 2
  let δ := deltaLossOf ϰ
  obtain ⟨hη, hLoss⟩ := cubic_loss_comparison hϰ hϰ₁
  have hLog := cubic_log_time_le hT hT₁ hη
  change 3 * δ + η ≤ 3 * lambda1Of ϰ / 2 at hLoss
  have hTexp : T ^ (-3 * δ - η) ≤ T ^ (-(3 * lambda1Of ϰ / 2)) :=
    Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by linarith only [hLoss])
  have hScale : T ^ (-δ) * T ^ (-2 * δ) * (1 + |Real.log T|) ≤
      (1 + η⁻¹) * T ^ (-(3 * lambda1Of ϰ / 2)) := by
    calc
      _ ≤ T ^ (-δ) * T ^ (-2 * δ) * ((1 + η⁻¹) * T ^ (-η)) :=
        mul_le_mul_of_nonneg_left hLog (by positivity)
      _ = (1 + η⁻¹) * T ^ (-3 * δ - η) := by
        rw [← Real.rpow_add hT,
          show T ^ (-δ + -2 * δ) * ((1 + η⁻¹) * T ^ (-η)) =
            (1 + η⁻¹) * (T ^ (-δ + -2 * δ) * T ^ (-η)) by ring,
          ← Real.rpow_add hT, show -δ + -2 * δ + -η = -3 * δ - η by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_left hTexp (by positivity)
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simp only [rawScale, Nat.cast_ofNat, ← Real.sqrt_eq_rpow]
  calc
    _ = A * D * (T ^ (-δ) * T ^ (-2 * δ) * (1 + |Real.log T|)) * Real.sqrt p := by ring
    _ ≤ A * D * ((1 + η⁻¹) * T ^ (-(3 * lambda1Of ϰ / 2))) * Real.sqrt p :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hScale (by positivity))
        (Real.sqrt_nonneg _)
    _ = (A * D * (1 + η⁻¹)) * T ^ (-(3 * lambda1Of ϰ / 2)) * Real.sqrt p := by ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right zero_le_one

section CubicCorrection

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω]

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₂" => Y ⊗[ℝ] Y
local notation "Y₃" => (Y ⊗[ℝ] Y) ⊗[ℝ] Y

noncomputable local instance {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] : NormedSpace ℝ (A ⊗[ℝ] B) :=
  (TensorProduct.instInnerProductSpace (𝕜 := ℝ)).toNormedSpace

local instance {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] : ContinuousSMul ℝ (A ⊗[ℝ] B) :=
  haveI := NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := A ⊗[ℝ] B)
  IsBoundedSMul.continuousSMul

private theorem cubicDefect_admissible_mono (I : Inputs S χ Ω) {C₀ ϰ T₀ T₁ : ℝ}
    (hI : I.Admissible C₀ ϰ T₀) (h : T₀ ≤ T₁) : I.Admissible C₀ ϰ T₁ :=
  ⟨hI.1, hI.2.1, ⟨hI.2.2.1.1, hI.2.2.1.2.trans h⟩, hI.2.2.2⟩

private theorem cubicDefect_small_kappa {ϰ : ℝ} (hϰ : 0 < ϰ) (hϰ₁ : ϰ < 1 / 2) :
    0 < kappaOf ϰ ∧ kappaOf ϰ < 2 / 3 := by
  refine ⟨pow_pos hϰ _, ?_⟩
  have h := pow_le_pow_of_le_one hϰ.le (show ϰ ≤ 1 by linarith)
    (show 1 ≤ (64 : ℕ) by decide)
  rw [pow_one] at h
  exact h.trans_lt (hϰ₁.trans (by norm_num))

private theorem cubicDefect_timeNorm_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T a : ℝ) (r : ℝ≥0∞) : timeRegLrENorm T a r (0 : ℝ → Torus2 → H) = 0 := by
  simpa only [zero_smul, enorm_zero, zero_mul] using
    timeRegLrENorm_smul T a r (0 : ℝ) (0 : ℝ → Torus2 → H)

private theorem cubicDefect_timeNorm_sub_le
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (T a : ℝ) {r : ℝ≥0∞} (hr : 1 ≤ r)
    (f g : ℝ → Torus2 → H) :
    timeRegLrENorm T a r (f - g) ≤ timeRegLrENorm T a r f + timeRegLrENorm T a r g := by
  have hn : timeRegLrENorm T a r (-g) = timeRegLrENorm T a r g := by
    simpa only [neg_one_smul, enorm_neg, enorm_one, one_mul] using
      timeRegLrENorm_smul T a r (-1 : ℝ) g
  rw [sub_eq_add_neg]
  exact (timeRegLrENorm_add_le T a hr f (-g)).trans_eq (congrArg (_ + ·) hn)

private theorem cubicDefect_fixed_cauchy {P : Measure Ω} [IsProbabilityMeasure P]
    {H : Type*} [AddCommGroup H] (N : H → ℝ≥0∞) (hZero : N 0 = 0)
    (hAdd : ∀ u v, N (u + v) ≤ N u + N v) (hSub : ∀ u v, N (u - v) ≤ N u + N v)
    (X : Ω → ℕ → H) {B : ℝ≥0∞} (hB : B < ⊤) {q : ℝ≥0∞} (hq : q < 1)
    (hMeas : ∀ j, AEMeasurable (fun ω => N (X ω (j + 1) - X ω j)) P)
    (hMom : ∀ j, eLpNorm (fun ω => N (X ω (j + 1) - X ω j)) (ENNReal.ofReal 2) P ≤
      B * q ^ j) :
    ∀ᵐ ω ∂P, Tendsto (fun mn : ℕ × ℕ => N (X ω mn.1 - X ω mn.2)) atTop (𝓝 0) := by
  have hf := cubicDefect_ae_tsum_lt_top hMeas hMom (by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_lt_top hB (ENNReal.inv_lt_top.2 (tsub_pos_of_lt hq)))
  exact hf.mono fun ω hw => cubicDefect_cauchy_of_adjacent N hZero hAdd hSub (X ω) hw

private theorem cubicDefect_control_at_input
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (I : Inputs S χ Ω) {C₀ ϰ T₀ C₁ D K b : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hC₀ : 2 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀)
    (hT₀ : T₀ ≤ 1 / 128) (hϰ₀ : 0 < ϰ) (hϰ₁ : ϰ < 1 / 2)
    (hI : I.Admissible C₀ ϰ T₀) (hC₁ : 0 ≤ C₁) (hD : 0 ≤ D) (hK : 0 ≤ K) (hb : 0 < b)
    (G : ℕ → ℝ → Torus2 → Y →L[ℝ] F)
    (hG : MixedNormControl I.T (8 / kappaOf ϰ) G (D * I.T ^ (-2 * deltaLossOf ϰ))
      (D * I.T⁻¹) (kappaOf ϰ / 16))
    (hSeries :
      let ζ := ((2 : ℝ)⁻¹) ^ (kappaOf ϰ / 16)
      let w : ℕ → ℝ≥0∞ := fun
        | 0 => ENNReal.ofReal (D * I.T ^ (-2 * deltaLossOf ϰ))
        | j + 1 =>
          ENNReal.ofReal (min (2 * (D * I.T ^ (-2 * deltaLossOf ϰ))) (D * I.T⁻¹ * ζ ^ j))
      ∑' j, w j ≤ ENNReal.ofReal (K * D * I.T ^ (-2 * deltaLossOf ϰ) * (1 + |Real.log I.T|)))
    (hm : ∀ H : ℝ → Torus2 → Y →L[ℝ] F,
      AEStronglyMeasurable (Function.uncurry H)
        ((volume.restrict (Icc 0 I.T)).prod (volume : Measure Torus2)) →
      let M := cubicDefect_mixedNorm I.T (8 / kappaOf ϰ) H
      let X (ω : Ω) (m : ℕ) (t : ℝ) (x : Torus2) := H t x (I.L ω m t x)
      let N := timeNorm (F := F) I ϰ (-3 * kappaOf ϰ / 2)
      M < ⊤ →
      AEMeasurable (fun ω => ⨆ m, N (X ω m)) I.P ∧
      (∀ p : ℝ, 2 ≤ p → eLpNorm (fun ω => ⨆ m, N (X ω m)) (ENNReal.ofReal p) I.P ≤
        ENNReal.ofReal (C₁ * I.T ^ (-deltaLossOf ϰ) * Real.sqrt p) * M) ∧
      ∀ p : ℝ, 2 ≤ p → ∀ m n : ℕ,
        eLpNorm (fun ω => N (X ω m - X ω n)) (ENNReal.ofReal p) I.P ≤
          ENNReal.ofReal (C₁ * I.T ^ (-deltaLossOf ϰ) * Real.sqrt p *
            (((2 : ℝ) ^ min m n)⁻¹) ^ b) * M) :
    Control I.P (fun ω m t x => G m t x (I.L ω m t x))
      (timeNorm I ϰ (-3 * kappaOf ϰ / 2)) 1
      (rawScale I.T ϰ (C₁ * (K * D) * (1 + (lambda1Of ϰ / 2)⁻¹) + 1) 3) := by
  let : IsProbabilityMeasure I.P := hI.1
  obtain ⟨hκ, hκ₂⟩ := cubicDefect_small_kappa hϰ₀ hϰ₁
  have hκ₁ : kappaOf ϰ < 1 := hκ₂.trans (by norm_num)
  let β := kappaOf ϰ / 16
  let ζ := ((2 : ℝ)⁻¹) ^ β
  have hT := hI.2.2.1.1
  have hShort : I.T ≤ 1 := hI.2.2.1.2.trans (hT₀.trans (by norm_num))
  let q := 8 / kappaOf ϰ
  have hq : 1 ≤ q := (le_div_iff₀ hκ).2 (by linarith)
  let a := -3 * kappaOf ϰ / 2
  let r := ENNReal.ofReal (rOf ϰ)
  have ha : a < 0 := by dsimp only [a]; linarith
  have ha₁ : -1 < a := by dsimp only [a]; linarith
  have hr : 1 ≤ r := ENNReal.one_le_ofReal.2 (one_le_rOf hϰ₀ (by linarith))
  let N := timeNorm (F := F) I ϰ a
  have hZero : N 0 = 0 := cubicDefect_timeNorm_zero I.T a r
  have hAdd := timeRegLrENorm_add_le (E := F) I.T a hr
  have hSub := cubicDefect_timeNorm_sub_le (H := F) I.T a hr
  let δ := deltaLossOf ϰ
  let H := cubicDefect_increment G
  let w : ℕ → ℝ≥0∞ := fun
    | 0 => ENNReal.ofReal (D * I.T ^ (-2 * δ))
    | j + 1 => ENNReal.ofReal (min (2 * (D * I.T ^ (-2 * δ))) (D * I.T⁻¹ * ζ ^ j))
  let M := cubicDefect_mixedNorm (E := Y →L[ℝ] F) I.T q
  let μ := ((volume : Measure ℝ).restrict (Icc 0 I.T)).prod (volume : Measure Torus2)
  have hHA : 0 ≤ D * I.T ^ (-2 * δ) := mul_nonneg hD (Real.rpow_nonneg hT.le _)
  have hH (j : ℕ) : AEStronglyMeasurable (Function.uncurry (H j)) μ ∧ M (H j) ≤ w j :=
    cubicDefect_increment_bound (f := G) hq hHA hG j
  have hW : ∑' j, w j ≤ ENNReal.ofReal (K * D * I.T ^ (-2 * δ) * (1 + |Real.log I.T|)) :=
    hSeries
  have hw (j : ℕ) : w j < ⊤ := by
    cases j <;> exact ENNReal.ofReal_lt_top
  have hHfin (j : ℕ) : M (H j) < ⊤ := (hH j).2.trans_lt (hw j)
  let X (j : ℕ) (ω : Ω) (m : ℕ) (t : ℝ) (x : Torus2) := H j t x (I.L ω m t x)
  let Z (ω : Ω) (m : ℕ) (t : ℝ) (x : Torus2) := G m t x (I.L ω m t x)
  let P (p : ℝ) := ENNReal.ofReal (C₁ * I.T ^ (-δ) * Real.sqrt p)
  have hM (j : ℕ) := hm (H j) (hH j).1 (hHfin j)
  have hMeasPair (G₁ G₂ : ℝ → Torus2 → Y →L[ℝ] F)
      (hG₁ : AEStronglyMeasurable (Function.uncurry G₁) μ) (hM₁ : M G₁ < ⊤)
      (hG₂ : AEStronglyMeasurable (Function.uncurry G₂) μ) (hM₂ : M G₂ < ⊤)
      (m n : ℕ) :
      AEMeasurable (fun ω => N (fun t x =>
        G₁ t x (I.L ω m t x) - G₂ t x (I.L ω n t x))) I.P := by
    refine cutoffLinearMultiplier_timeRegLrENorm_sub_aemeasurable I hC₀ hχ hT₀
      hκ hκ₁ hI hq ha₁ ha hr ENNReal.ofReal_ne_top G₁ G₂ ?_ m n
    intro J hJ
    rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using hJ : J = G₁ ∨ J = G₂)
      with rfl | rfl
    · exact ⟨hG₁, hM₁⟩
    · exact ⟨hG₂, hM₂⟩
  have hMeas (m : ℕ) : AEMeasurable (fun ω => N (Z ω m)) I.P := by
    have h : M (G m) < ⊤ :=
      ((le_iSup (M ∘ G) m).trans hG.2.1).trans_lt ENNReal.ofReal_lt_top
    have hM₀ : M 0 < ⊤ := by simp [M, cubicDefect_mixedNorm]
    simpa only [Z, Pi.zero_apply, zero_apply, sub_zero] using
      hMeasPair (G m) 0 (hG.1 m) h aestronglyMeasurable_const hM₀ m m
  have hTel (ω : Ω) (m : ℕ) : Z ω m = ∑ j ∈ Finset.range (m + 1), X j ω m := by
    funext t x
    simp only [Z, X, Finset.sum_apply]
    have hh := congrArg (fun J : ℝ → Torus2 → Y →L[ℝ] F => J t x (I.L ω m t x))
      (cubicDefect_sum_increment G m)
    simpa only [Finset.sum_apply, sum_apply, H] using hh.symm
  have hFix (j : ℕ) : ∀ᵐ ω ∂I.P,
      Tendsto (fun mn : ℕ × ℕ => N (X j ω mn.1 - X j ω mn.2)) atTop (𝓝 0) := by
    let z := ENNReal.ofReal (((2 : ℝ)⁻¹) ^ b)
    have hz : z < 1 := by
      rw [show z = ENNReal.ofReal (((2 : ℝ)⁻¹) ^ b) from rfl, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).2
        (Real.rpow_lt_one (by norm_num) (by norm_num) hb)
    refine cubicDefect_fixed_cauchy N hZero hAdd hSub (X j)
      (B := P 2 * w j) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hw j)) hz ?_ ?_
    · intro m
      exact hMeasPair (H j) (H j) (hH j).1 (hHfin j) (hH j).1 (hHfin j) (m + 1) m
    · intro m
      refine ((hM j).2.2 2 le_rfl (m + 1) m).trans ?_
      rw [min_eq_right (Nat.le_succ m), ENNReal.ofReal_mul (by positivity), cubic_eps_rpow,
        ENNReal.ofReal_pow (by positivity)]
      change P 2 * z ^ m * M (H j) ≤ P 2 * w j * z ^ m
      rw [mul_right_comm (P 2)]
      exact mul_le_mul_left (mul_le_mul_right (hH j).2 _) _
  have hStoch := cubicDefect_telescope N hZero hAdd hSub X w
    (hW.trans_lt ENNReal.ofReal_lt_top) P ENNReal.ofReal_lt_top
    (fun j => (hM j).1)
    (fun j p hp => ((hM j).2.1 p hp).trans (mul_le_mul_right (hH j).2 _))
    hFix Z hTel hMeas
  refine ⟨⟨AEMeasurable.iSup hMeas, fun p hp => ?_⟩, hMeas, hStoch.2⟩
  refine (hStoch.1 p hp).trans ((mul_le_mul_right hW _).trans ?_)
  have hD' : 0 ≤ K * D := mul_nonneg hK hD
  have h := cubicDefect_time_budget (p := p) hT hShort hϰ₀ hϰ₁ hC₁ hD'
  simpa only [P, Nat.cast_one] using h

private theorem cubicDefect_control_of_covariance_map
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (L : E →L[ℝ] Y →L[ℝ] F)
    (f : ∀ {Ω : Type*} [MeasurableSpace Ω], Inputs S χ Ω → ℝ → ℕ → ℝ → Torus2 → E)
    (hv : UniformBound S χ (fun I ϰ C =>
      MixedNormControl I.T (8 / kappaOf ϰ) (f I ϰ)
        (C * I.T ^ (-2 * deltaLossOf ϰ)) (C * I.T⁻¹) (kappaOf ϰ / 16))) :
    UniformBound S χ (fun I ϰ C =>
      Control I.P (fun ω m t x => L (f I ϰ m t x) (I.L ω m t x))
        (timeNorm I ϰ (-3 * kappaOf ϰ / 2)) 1 (rawScale I.T ϰ C 3)) := by
  have hm := cutoffLinearMultiplier_bounds S hχ F
  unfold UniformBound at hm hv ⊢
  filter_upwards [hm, hv, eventually_ge_atTop (2 * ‖S.bracket.toContinuousBilinearMap‖)]
    with C₀ hm hv hC₀
  filter_upwards [hm, hv, eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with ϰ hm hv hϰ hϰ₁
  have hϰ₀ : 0 < ϰ := hϰ
  obtain ⟨hκ, _⟩ := cubicDefect_small_kappa hϰ₀ hϰ₁
  let ζ := ((2 : ℝ)⁻¹) ^ (kappaOf ϰ / 16)
  have hζ : 0 < ζ := Real.rpow_pos_of_pos (by norm_num) _
  have hζ₁ : ζ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  obtain ⟨K, hK, hSum⟩ := cubicDefect_sum_increment_weights hζ hζ₁
  obtain ⟨T₁, hT₁, C₁, hC₁, hm⟩ := hm
  obtain ⟨T₂, hT₂, C₂, hC₂, hv⟩ := hv
  let T₀ := min T₁ T₂
  have hT₀ : T₀ ∈ Ioc (0 : ℝ) (1 / 128) :=
    ⟨lt_min hT₁.1 hT₂.1, (min_le_left _ _).trans hT₁.2⟩
  let : NormedAddCommGroup (Y →L[ℝ] F) :=
    ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := Y) (F := F)
  let : NormedSpace ℝ (Y →L[ℝ] F) :=
    ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (E := Y) (F := F)
  let D := ‖L‖ * C₂
  let C := C₁ * (K * D) * (1 + (lambda1Of ϰ / 2)⁻¹) + 1
  have hD : 0 ≤ D := mul_nonneg (ContinuousLinearMap.opNorm_nonneg L) hC₂.le
  have hlam := (cubic_loss_comparison hϰ₀ hϰ₁).1
  refine ⟨T₀, hT₀, C, by dsimp only [C]; positivity, ?_⟩
  intro Ω _ I hI
  let G (m : ℕ) (t : ℝ) (x : Torus2) := L (f I ϰ m t x)
  have hI₁ := cubicDefect_admissible_mono I hI (min_le_left _ _)
  have hI₂ := cubicDefect_admissible_mono I hI (min_le_right _ _)
  have hT := hI.2.2.1.1
  have hShort : I.T ≤ 1 := hI.2.2.1.2.trans (hT₀.2.trans (by norm_num))
  have hG : MixedNormControl I.T (8 / kappaOf ϰ) G (D * I.T ^ (-2 * deltaLossOf ϰ))
      (D * I.T⁻¹) (kappaOf ϰ / 16) := by
    simpa only [D, mul_assoc] using cubicDefect_mixedControl_map L (hv I hI₂)
  obtain ⟨b, hb, hFixed⟩ := hm I hI₁
  refine cubicDefect_control_at_input I hχ hC₀ hT₀.2 hϰ₀ hϰ₁ hI
    hC₁.le hD hK.le hb G hG (hSum hT hShort (pow_nonneg hϰ₀.le _) hD) ?_
  exact hFixed (-3 * kappaOf ϰ / 2) (by simp)

/-- Internal. The cutoff-dependent variance correction has first-chaos moments and
an almost-sure two-cutoff limit in the cubic temporal norm. -/
theorem cutoffPowerThree_varianceDefect_control
    (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    UniformBound S χ (fun I ϰ C =>
      Control I.P
        (fun ω m t x =>
          cutoffCubicContraction (varianceDefect I ϰ m t x) (I.L ω m t x))
        (timeNorm I ϰ (-3 * kappaOf ϰ / 2)) 1 (rawScale I.T ϰ C 3)) := by
  let L : Y₂ →L[ℝ] Y →L[ℝ] Y₃ := cutoffCubicContraction
  let : FiniteDimensional ℝ Y₃ := inferInstance
  have hVar := cutoffVarianceDefect_control S hχ
  have h := cubicDefect_control_of_covariance_map (E := Y₂) (F := Y₃) S hχ L
    (fun I ϰ => varianceDefect I ϰ)
  exact h hVar

/-- Internal (#106). The renormalized cubic cutoff power is controlled in the temporal norm
`timeNorm I ϰ (−3κ/2)` at chaos degree 3 (plan §8). -/
theorem cutoffPowerThree_control (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (_hχ : χ ∈ dyadicCutoffClass) :
    UniformBound S χ (fun I ϰ C =>
      Control I.P (fun ω m => (I.D ϰ ω m).powerThree)
        (timeNorm I ϰ (-3 * kappaOf ϰ / 2)) 3 (rawScale I.T ϰ C 3)) := by
  have hc := cutoffCenteredPowerThree_control S _hχ
  have hv := cutoffPowerThree_varianceDefect_control S _hχ
  unfold UniformBound at hc hv ⊢
  filter_upwards [hc, hv] with C₀ hc hv
  filter_upwards [hc, hv, eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with ϰ hc hv hϰ hϰ₁
  have hϰ₀ : 0 < ϰ := hϰ
  have hϰ₂ : ϰ ≤ 1 := by linarith
  obtain ⟨hκ, hκ₂⟩ := cubicDefect_small_kappa hϰ₀ hϰ₁
  have hκ₁ : kappaOf ϰ < 1 := hκ₂.trans (by norm_num)
  obtain ⟨T₁, hT₁, C₁, hC₁, hc⟩ := hc
  obtain ⟨T₂, hT₂, C₂, hC₂, hv⟩ := hv
  let T₀ := min T₁ T₂
  have hT₀ : T₀ ∈ Ioc (0 : ℝ) (1 / 128) :=
    ⟨lt_min hT₁.1 hT₂.1, (min_le_left _ _).trans hT₁.2⟩
  refine ⟨T₀, hT₀, C₁ + C₂, add_pos hC₁ hC₂, ?_⟩
  intro Ω _ I hI
  let : IsProbabilityMeasure I.P := hI.1
  have hT := hI.2.2.1.1
  have hShort : I.T ≤ 1 := hI.2.2.1.2.trans (hT₀.2.trans (by norm_num))
  obtain ⟨hcMom, _, hcLim⟩ := hc I (cubicDefect_admissible_mono I hI (min_le_left _ _))
  obtain ⟨hvMom, _, hvLim⟩ := hv I (cubicDefect_admissible_mono I hI (min_le_right _ _))
  let a := -3 * kappaOf ϰ / 2
  let r := ENNReal.ofReal (rOf ϰ)
  have ha : a < 0 := by dsimp only [a]; linarith
  have hr : 1 ≤ r := ENNReal.one_le_ofReal.2 (one_le_rOf hϰ₀ hϰ₂)
  let N := timeNorm (F := Y₃) I ϰ a
  let X (ω : Ω) (m : ℕ) := (I.D ϰ ω m).powerThree
  let Yc := cutoffCenteredPowerThree I
  let Z (ω : Ω) (m : ℕ) (t : ℝ) (x : Torus2) :=
    cutoffCubicContraction (varianceDefect I ϰ m t x) (I.L ω m t x)
  have he (ω : Ω) (m : ℕ) (t : ℝ) (ht : t ∈ Ioc 0 I.T) (x : Torus2) :
      X ω m t x = Yc ω m t x + Z ω m t x :=
    cutoffPowerThree_eq_wick_add_varianceDefect I _hχ hT₀.2 hκ hκ₁ hI ω m
      (Ioc_subset_Icc_self ht) x
  have hMeas (m : ℕ) : AEMeasurable (fun ω => N (X ω m)) I.P :=
    cutoffPowerThree_timeNorm_aemeasurable I _hχ hT₀.2 hϰ₀ hϰ₂ hκ₂ hI m
  have hSup : AEMeasurable (fun ω => ⨆ m, N (X ω m)) I.P := AEMeasurable.iSup hMeas
  have hDom (ω : Ω) : (⨆ m, N (X ω m)) ≤ (⨆ m, N (Yc ω m)) + (⨆ m, N (Z ω m)) := by
    refine iSup_le fun m => ?_
    have h : N (X ω m) = N (Yc ω m + Z ω m) :=
      timeRegLrENorm_congr_of_neg r ha fun t ht => funext (he ω m t ht)
    rw [h]
    exact (timeRegLrENorm_add_le I.T a hr _ _).trans
      (add_le_add (le_iSup (fun j => N (Yc ω j)) m) (le_iSup (fun j => N (Z ω j)) m))
  refine ⟨⟨hSup, fun p hp => ?_⟩, hMeas, ?_⟩
  · let S₁ (ω : Ω) := ⨆ m, N (Yc ω m)
    let S₂ (ω : Ω) := ⨆ m, N (Z ω m)
    have hp₁ : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 (by linarith)
    have h1 : eLpNorm S₁ (ENNReal.ofReal p) I.P ≤ ENNReal.ofReal
        (rawScale I.T ϰ C₁ 3 * p ^ (3 / 2 : ℝ)) := by
      obtain ⟨hη, hδ⟩ := cubic_loss_comparison hϰ₀ hϰ₁
      refine (hcMom.2 p hp).trans ?_
      have hScale : (I.T ^ (-deltaLossOf ϰ)) ^ 3 ≤ I.T ^ (-(3 * lambda1Of ϰ / 2)) := by
        rw [← Real.rpow_mul_natCast hT.le]
        exact Real.rpow_le_rpow_of_exponent_ge hT hShort (by push_cast; linarith only [hη, hδ])
      rw [rawScale]
      push_cast
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hScale hC₁.le) (by positivity))
    have h2 : eLpNorm S₂ (ENNReal.ofReal p) I.P ≤ ENNReal.ofReal
        (rawScale I.T ϰ C₂ 3 * p ^ (3 / 2 : ℝ)) := by
      refine (hvMom.2 p hp).trans ?_
      push_cast
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
        (by unfold rawScale; positivity))
    calc
      _ ≤ eLpNorm (S₁ + S₂) (ENNReal.ofReal p) I.P :=
        eLpNorm_mono_enorm hSup.aestronglyMeasurable
          (fun ω => by simpa only [enorm_eq_self, Pi.add_apply, S₁, S₂] using hDom ω)
      _ ≤ eLpNorm S₁ (ENNReal.ofReal p) I.P + eLpNorm S₂ (ENNReal.ofReal p) I.P :=
        eLpNorm_add_le hp₁
      _ ≤ _ := (add_le_add h1 h2).trans_eq (by
        unfold rawScale
        push_cast
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring)
  · filter_upwards [hcLim, hvLim] with ω hY hZ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_add] using hY.add hZ) (fun _ => zero_le) ?_
    intro mn
    have hDiff : N (X ω mn.1 - X ω mn.2) =
        N ((Yc ω mn.1 - Yc ω mn.2) + (Z ω mn.1 - Z ω mn.2)) := by
      apply timeRegLrENorm_congr_of_neg r ha
      intro t ht
      funext x
      simp only [Pi.sub_apply, Pi.add_apply, he ω mn.1 t ht x, he ω mn.2 t ht x,
        add_sub_add_comm]
    exact hDiff.le.trans (timeRegLrENorm_add_le I.T a hr _ _)

end CubicCorrection

end YangMillsGlobal.Proofs.CutoffEnhancement

end
