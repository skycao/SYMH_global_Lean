/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # Conditional Minkowski inequality for `condLExp`

Weighted convexity gives an almost-everywhere bound for each pair of positive rational
upper bounds on the two conditional roots. A countable intersection allows these bounds
to approach the roots at each sample point where both roots are finite.
-/

public section

namespace YangMillsGlobal

open MeasureTheory
open scoped ENNReal

/-- Finite positive bounds on the two conditional roots yield a bound on the root
for their sum by applying the weighted power inequality before conditioning. -/
private theorem condLExp_rpow_add_le_of_le {Ω : Type*} {m₀ m : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} {p : ℝ} (hp : 1 ≤ p) {X Y : Ω → ℝ≥0∞}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {a b : ℝ≥0∞}
    (ha₀ : a ≠ 0) (ha : a ≠ ⊤) (hb₀ : b ≠ 0) (hb : b ≠ ⊤) :
    ∀ᵐ ω ∂P, condLExp m P (fun ω' => X ω' ^ p) ω ^ (1 / p) ≤ a →
      condLExp m P (fun ω' => Y ω' ^ p) ω ^ (1 / p) ≤ b →
      condLExp m P (fun ω' => (X ω' + Y ω') ^ p) ω ^ (1 / p) ≤ a + b := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  let s := a + b
  let u := a / s
  let v := b / s
  have hs₀ : s ≠ 0 := by simp [s, ha₀]
  have hs : s ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ha, hb⟩
  have huv : u + v = 1 := by
    change a / s + b / s = 1
    rw [ENNReal.div_add_div_same, ENNReal.div_self hs₀ hs]
  let f : Ω → ℝ≥0∞ := fun ω => X ω ^ p
  let g : Ω → ℝ≥0∞ := fun ω => Y ω ^ p
  let k : Ω → ℝ≥0∞ := fun ω => (X ω + Y ω) ^ p
  have hf : AEMeasurable f P := hX.pow_const p
  have hg : AEMeasurable g P := hY.pow_const p
  have hk : AEMeasurable k P := (hX.add hY).pow_const p
  have hpoint : (s ^ p)⁻¹ • k ≤ᵐ[P] (u / a ^ p) • f + (v / b ^ p) • g :=
    Filter.Eventually.of_forall fun ω => by
      have hmean := ENNReal.rpow_arith_mean_le_arith_mean2_rpow u v (X ω / a) (Y ω / b) huv hp
      dsimp only [u, v] at hmean
      rw [mul_comm (a / s), ENNReal.div_mul_div_cancel ha₀ ha,
        mul_comm (b / s), ENNReal.div_mul_div_cancel hb₀ hb, ENNReal.div_add_div_same] at hmean
      simp only [ENNReal.div_rpow_of_nonneg _ _ hp₀.le] at hmean
      simpa only [u, v, f, g, k, Pi.smul_apply, Pi.add_apply, smul_eq_mul, div_eq_mul_inv,
        mul_comm, mul_left_comm, mul_assoc] using hmean
  have hadd := condLExp_add_left (mΩ := m) ((v / b ^ p) • g)
    (X := (u / a ^ p) • f) (aemeasurable_const.mul hf)
  filter_upwards [condLExp_mono (mΩ := m) hpoint, hadd,
    condLExp_smul (mΩ := m) f hf (u / a ^ p),
    condLExp_smul (mΩ := m) g hg (v / b ^ p),
    condLExp_smul (mΩ := m) k hk (s ^ p)⁻¹] with ω hle heq hfω hgω hkω
  intro hA hB
  change condLExp m P f ω ^ (1 / p) ≤ a at hA
  change condLExp m P g ω ^ (1 / p) ≤ b at hB
  change condLExp m P k ω ^ (1 / p) ≤ s
  rw [one_div, ENNReal.rpow_inv_le_iff hp₀] at hA hB ⊢
  have hnormalized : condLExp m P k ω / s ^ p ≤ (u / a ^ p) * condLExp m P f ω +
      (v / b ^ p) * condLExp m P g ω := by
    have h := hle.trans_eq heq
    simp only [Pi.add_apply] at h
    rw [hfω, hgω, hkω] at h
    simpa only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm (s ^ p)⁻¹] using h
  have hcancel {t w : ℝ≥0∞} (ht₀ : t ≠ 0) (ht : t ≠ ⊤) : w / t ^ p * t ^ p = w :=
    ENNReal.div_mul_cancel (by simpa [ENNReal.rpow_eq_zero_iff_of_pos hp₀] using ht₀)
      (ENNReal.rpow_ne_top_of_nonneg hp₀.le ht)
  have hle_one : condLExp m P k ω / s ^ p ≤ 1 := calc
    _ ≤ (u / a ^ p) * condLExp m P f ω + (v / b ^ p) * condLExp m P g ω := hnormalized
    _ ≤ (u / a ^ p) * a ^ p + (v / b ^ p) * b ^ p := by gcongr
    _ = 1 := by rw [hcancel ha₀ ha, hcancel hb₀ hb, huv]
  simpa only [one_mul] using (ENNReal.div_le_iff
    (by simpa [ENNReal.rpow_eq_zero_iff_of_pos hp₀] using hs₀)
    (ENNReal.rpow_ne_top_of_nonneg hp₀.le hs)).mp hle_one

/-- Conditional Minkowski inequality for nonnegative random variables. -/
theorem condLExp_rpow_add_le {Ω : Type*} {m₀ m : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    (hm : m ≤ m₀) [SigmaFinite (P.trim hm)] {p : ℝ} (hp : 1 ≤ p)
    {X Y : Ω → ℝ≥0∞} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    (fun ω => condLExp m P (fun ω' => (X ω' + Y ω') ^ p) ω ^ (1 / p)) ≤ᵐ[P]
      fun ω => condLExp m P (fun ω' => X ω' ^ p) ω ^ (1 / p) +
        condLExp m P (fun ω' => Y ω' ^ p) ω ^ (1 / p) := by
  let upper (q : {q : ℚ // 0 < (q : ℝ)}) := ENNReal.ofReal (q.val : ℝ)
  have hbounds : ∀ᵐ ω ∂P, ∀ q r,
      condLExp m P (fun ω' => X ω' ^ p) ω ^ (1 / p) ≤ upper q →
      condLExp m P (fun ω' => Y ω' ^ p) ω ^ (1 / p) ≤ upper r →
      condLExp m P (fun ω' => (X ω' + Y ω') ^ p) ω ^ (1 / p) ≤ upper q + upper r := by
    refine ae_all_iff.2 fun q => ae_all_iff.2 fun r => ?_
    exact condLExp_rpow_add_le_of_le hp hX hY
      (ENNReal.ofReal_pos.mpr q.property).ne' ENNReal.ofReal_ne_top
      (ENNReal.ofReal_pos.mpr r.property).ne' ENNReal.ofReal_ne_top
  filter_upwards [hbounds] with ω hω
  let A := condLExp m P (fun ω' => X ω' ^ p) ω ^ (1 / p)
  let B := condLExp m P (fun ω' => Y ω' ^ p) ω ^ (1 / p)
  change _ ≤ A + B
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin => ?_
  obtain ⟨hA, hB⟩ := ENNReal.add_lt_top.mp hfin
  have hhalf : 0 < (ε : ℝ) / 2 := by positivity
  obtain ⟨q, hqA, hqε⟩ := exists_rat_btwn (lt_add_of_pos_right A.toReal hhalf)
  obtain ⟨r, hrB, hrε⟩ := exists_rat_btwn (lt_add_of_pos_right B.toReal hhalf)
  have hq₀ : 0 < (q : ℝ) := ENNReal.toReal_nonneg.trans_lt hqA
  have hr₀ : 0 < (r : ℝ) := ENNReal.toReal_nonneg.trans_lt hrB
  have hAq : A ≤ ENNReal.ofReal (q : ℝ) := (ENNReal.ofReal_toReal hA.ne).symm ▸
    ENNReal.ofReal_le_ofReal hqA.le
  have hBr : B ≤ ENNReal.ofReal (r : ℝ) := (ENNReal.ofReal_toReal hB.ne).symm ▸
    ENNReal.ofReal_le_ofReal hrB.le
  calc
    _ ≤ ENNReal.ofReal (q : ℝ) + ENNReal.ofReal (r : ℝ) := hω ⟨q, hq₀⟩ ⟨r, hr₀⟩ hAq hBr
    _ = ENNReal.ofReal ((q : ℝ) + (r : ℝ)) := (ENNReal.ofReal_add hq₀.le hr₀.le).symm
    _ ≤ ENNReal.ofReal (A.toReal + B.toReal + ε) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = A + B + ε := by
      rw [ENNReal.ofReal_add (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          ε.coe_nonneg, ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hA.ne, ENNReal.ofReal_toReal hB.ne, ENNReal.ofReal_coe_nnreal]

end YangMillsGlobal

end
