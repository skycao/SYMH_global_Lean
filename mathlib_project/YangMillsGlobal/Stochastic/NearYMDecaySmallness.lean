/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Scalar small-time estimates for the near–Yang–Mills decay error -/

public section

open Filter
open scoped Topology

namespace YangMillsGlobal.Proofs

private theorem tendsto_pow105_exp_neg_quarter :
    Tendsto (fun v : ℝ => v ^ 105 * Real.exp (-v / 4)) atTop (𝓝 0) := by
  have hscale : Tendsto (fun v : ℝ => v / 4) atTop atTop := by
    convert tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4) using 1
    ext v
    dsimp [id]
    ring
  have hbase := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 105).comp hscale
  have hmul : Tendsto
      (fun v : ℝ => (4 : ℝ) ^ 105 * ((v / 4) ^ 105 * Real.exp (-(v / 4))))
      atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds :
      Tendsto (fun _ : ℝ => (4 : ℝ) ^ 105) atTop (𝓝 ((4 : ℝ) ^ 105))).mul hbase)
  convert hmul using 1
  ext v
  have hv : v = 4 * (v / 4) := by ring
  rw [hv]
  rw [show -((4 * (v / 4)) / 4) = -(v / 4) by congr 1; field_simp]
  rw [mul_pow]
  ring_nf

/-- Under the logarithmic curvature and flow bounds, the scaled flow error and
the Mehler replacement error stay bounded at small positive durations. -/
theorem eventually_nearYM_scalar_smallness (cstar C₁ K : ℝ) (hcstar : 0 ≤ cstar)
    (hC₁ : 0 ≤ C₁) (hK : 0 ≤ K) (hKc : 2 * K * cstar ≤ 1 / 4) :
    ∀ᶠ U : ℝ in 𝓝[>] (0 : ℝ),
      1 ≤ Real.log (|Real.log U|) ∧ Real.log (|Real.log U|) ≤ U⁻¹ ∧
      ∀ (Φ Υ : ℝ), 0 ≤ Φ →
        Φ ≤ cstar * Real.log (|Real.log U|) / U →
        0 ≤ Υ → Υ ≤ C₁ * (Real.log (|Real.log U|)) ^ 100 /
          (Real.sqrt (|Real.log U|) * U) →
        let c₀ := U * (1 + U * Φ) ^ 5 * Υ * (1 + U * Υ) ^ 5
        Real.exp (K * U * Φ) ^ 2 * (c₀ + U ^ 10) ≤ 1 ∧
          Real.exp (K * U * Φ) ^ 2 * U * Υ ≤ 1 ∧ c₀ ≤ 1 := by
  let L (u : ℝ) := |Real.log u|
  let ℓ (u : ℝ) := Real.log (L u)
  have hL : Tendsto L (𝓝[>] (0 : ℝ)) atTop := by
    exact tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hℓ : Tendsto ℓ (𝓝[>] (0 : ℝ)) atTop :=
    Real.tendsto_log_atTop.comp hL
  let A := 32 * C₁ * (1 + cstar) ^ 5
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hfactor : 1 ≤ (1 + cstar) ^ 5 := one_le_pow₀ (by linarith)
  have hC : C₁ ≤ A := by
    dsimp [A]
    calc
      C₁ = C₁ * 1 := by ring
      _ ≤ C₁ * (1 + cstar) ^ 5 := mul_le_mul_of_nonneg_left hfactor hC₁
      _ ≤ 32 * (C₁ * (1 + cstar) ^ 5) := by
        calc
          C₁ * (1 + cstar) ^ 5 = 1 * (C₁ * (1 + cstar) ^ 5) := by ring
          _ ≤ 32 * (C₁ * (1 + cstar) ^ 5) :=
            mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 32)
              (mul_nonneg hC₁ (pow_nonneg (by linarith : 0 ≤ 1 + cstar) 5))
      _ = 32 * C₁ * (1 + cstar) ^ 5 := by ring
  have hsmallAtTop : ∀ᶠ v : ℝ in atTop, A * v ^ 105 * Real.exp (-v / 4) < 1 / 2 := by
    have hA0 : Tendsto (fun v : ℝ => A * (v ^ 105 * Real.exp (-v / 4))) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℝ => A) atTop (𝓝 A)).mul
        tendsto_pow105_exp_neg_quarter)
    filter_upwards [hA0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with v hv
    simpa [mul_assoc] using hv
  have hsmall : ∀ᶠ U : ℝ in 𝓝[>] (0 : ℝ),
      A * (ℓ U) ^ 105 * Real.exp (-ℓ U / 4) < 1 / 2 := hℓ.eventually hsmallAtTop
  have hUless : ∀ᶠ U : ℝ in 𝓝[>] (0 : ℝ), U < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hLlarge : ∀ᶠ U : ℝ in 𝓝[>] (0 : ℝ), 1 ≤ L U :=
    hL.eventually (Ici_mem_atTop 1)
  have hℓlarge : ∀ᶠ U : ℝ in 𝓝[>] (0 : ℝ), 1 ≤ ℓ U :=
    hℓ.eventually (Ici_mem_atTop 1)
  filter_upwards [self_mem_nhdsWithin, hUless, hLlarge, hℓlarge, hsmall]
    with U hU hUless hLlarge hℓlarge hsmallU
  have hU₀ : 0 < U := hU
  have hLogU := Real.log_neg hU₀ hUless
  have hLogInv : |Real.log U| ≤ U⁻¹ := by
    rw [abs_of_neg hLogU, ← Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hU₀)]
  have hLogLog : ℓ U ≤ L U := by
    dsimp only [ℓ]
    have hLpos : 0 < L U := by linarith
    linarith [Real.log_le_sub_one_of_pos hLpos]
  refine ⟨hℓlarge, hLogLog.trans hLogInv, ?_⟩
  intro Φ Υ hΦ hΦbound hΥ hΥbound
  let L₀ := L U
  let v := ℓ U
  let c₀ := U * (1 + U * Φ) ^ 5 * Υ * (1 + U * Υ) ^ 5
  let E := Real.exp (K * U * Φ) ^ 2
  have hL₀ : 0 < L₀ := by dsimp [L₀]; linarith [hLlarge]
  have hv : 1 ≤ v := hℓlarge
  have hv0 : 0 ≤ v := le_trans (by norm_num) hv
  have hlogU : Real.log U < 0 := Real.log_neg hU hUless
  have hLval : L₀ = -Real.log U := by
    dsimp [L₀, L]
    rw [abs_of_neg hlogU]
  have hlogU' : Real.log U = -L₀ := by linarith [hLval]
  have hUexp : U = Real.exp (-L₀) := by
    calc
      U = Real.exp (Real.log U) := (Real.exp_log hU).symm
      _ = Real.exp (-L₀) := by rw [hlogU']
  have hLexp : L₀ = Real.exp v := by
    calc
      L₀ = Real.exp (Real.log L₀) := (Real.exp_log hL₀).symm
      _ = Real.exp v := rfl
  have hroot : Real.sqrt L₀ = Real.exp (v / 2) := by
    rw [hLexp]
    exact (Real.exp_half v).symm
  have hvL : v ≤ L₀ := by
    rw [hLexp]
    exact le_trans (by linarith) (Real.add_one_le_exp v)
  have hUΦ : U * Φ ≤ cstar * v := by
    calc
      U * Φ ≤ U * (cstar * v / U) := mul_le_mul_of_nonneg_left hΦbound hU.le
      _ = cstar * v := by field_simp [hU.ne']
  have hUΥ : U * Υ ≤ C₁ * v ^ 100 * Real.exp (-v / 2) := by
    have hmul := mul_le_mul_of_nonneg_left hΥbound hU.le
    calc
      U * Υ ≤ U * (C₁ * v ^ 100 / (Real.sqrt L₀ * U)) := hmul
      _ = C₁ * v ^ 100 * Real.exp (-v / 2) := by
        rw [hroot]
        calc
          U * (C₁ * v ^ 100 / (Real.exp (v / 2) * U)) =
              C₁ * v ^ 100 / Real.exp (v / 2) := by
            field_simp [hU.ne', Real.exp_ne_zero]
          _ = C₁ * v ^ 100 * Real.exp (-v / 2) := by
            rw [show -v / 2 = -(v / 2) by ring, Real.exp_neg, div_eq_mul_inv]
  have hphiFactor : 1 + U * Φ ≤ (1 + cstar) * v := by
    calc
      1 + U * Φ ≤ 1 + cstar * v := by linarith [hUΦ]
      _ ≤ (1 + cstar) * v := by nlinarith [hcstar, hv]
  have hUPhiNonneg : 0 ≤ U * Φ := mul_nonneg hU.le hΦ
  have hphiBase : 0 ≤ 1 + U * Φ := by linarith [hUPhiNonneg]
  have hphiPow : (1 + U * Φ) ^ 5 ≤ ((1 + cstar) * v) ^ 5 :=
    pow_le_pow_left₀ hphiBase hphiFactor 5
  have hratioExp : C₁ * v ^ 100 * Real.exp (-v / 2) ≤ 1 := by
    have hvpow : v ^ 100 ≤ v ^ 105 := by gcongr; norm_num
    have hexp : Real.exp (-v / 2) ≤ Real.exp (-v / 4) :=
      Real.exp_le_exp.mpr (by linarith [hv0])
    calc
      C₁ * v ^ 100 * Real.exp (-v / 2) ≤ C₁ * v ^ 105 * Real.exp (-v / 2) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvpow hC₁)
          (Real.exp_nonneg _)
      _ ≤ C₁ * v ^ 105 * Real.exp (-v / 4) := by
        exact mul_le_mul_of_nonneg_left hexp (mul_nonneg hC₁ (pow_nonneg hv0 105))
      _ ≤ A * v ^ 105 * Real.exp (-v / 4) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC (pow_nonneg hv0 105)) (Real.exp_nonneg _)
      _ ≤ 1 := le_trans (le_of_lt hsmallU) (by norm_num)
  have hEeq : E = Real.exp (2 * K * U * Φ) := by
    dsimp [E]
    calc
      Real.exp (K * U * Φ) ^ 2 = Real.exp (K * U * Φ) * Real.exp (K * U * Φ) := by ring
      _ = Real.exp (K * U * Φ + K * U * Φ) := (Real.exp_add _ _).symm
      _ = Real.exp (2 * K * U * Φ) := by congr 1; ring
  have hEshape : E = Real.exp (K * (U * Φ)) ^ 2 := by
    dsimp [E]
    congr 1
    congr 1
    ring
  have hE : E ≤ Real.exp (v / 4) := by
    rw [hEeq]
    apply Real.exp_le_exp.mpr
    calc
      2 * K * U * Φ = 2 * K * (U * Φ) := by ring
      _ ≤ 2 * K * (cstar * v) := mul_le_mul_of_nonneg_left hUΦ (by positivity)
      _ = (2 * K * cstar) * v := by ring
      _ ≤ (1 / 4) * v := mul_le_mul_of_nonneg_right hKc hv0
      _ = v / 4 := by ring
  have hEge : 1 ≤ E := by
    have hx : 0 ≤ K * U * Φ := mul_nonneg (mul_nonneg hK hU.le) hΦ
    dsimp [E]
    have he : 1 ≤ Real.exp (K * U * Φ) := Real.one_le_exp_iff.mpr hx
    simpa using pow_le_pow_left₀ (by norm_num) he 2
  have hUpsNonneg : 0 ≤ U * Υ := mul_nonneg hU.le hΥ
  have hUpsBase : 0 ≤ 1 + U * Υ := by linarith [hUpsNonneg]
  have hupsFactor : (1 + U * Υ) ^ 5 ≤ 2 ^ 5 := by
    have hfac : 1 + U * Υ ≤ 2 := by nlinarith [hUΥ, hratioExp]
    exact pow_le_pow_left₀ hUpsBase hfac 5
  have hc0nonneg : 0 ≤ c₀ := by
    dsimp [c₀]
    exact mul_nonneg (mul_nonneg (mul_nonneg hU.le (pow_nonneg (by positivity) _)) hΥ)
      (pow_nonneg (by positivity) _)
  have hC₀Exp : E * c₀ ≤ 1 / 2 := by
    have hbound : E * c₀ ≤
        Real.exp (v / 4) * ((1 + cstar) * v) ^ 5 *
          (C₁ * v ^ 100 * Real.exp (-v / 2)) * 2 ^ 5 := by
      dsimp [c₀]
      calc
        _ = E * ((1 + U * Φ) ^ 5 * (U * Υ) * (1 + U * Υ) ^ 5) := by ring
        _ ≤ _ := by
          let p := (1 + U * Φ) ^ 5
          let q := U * Υ
          let r := (1 + U * Υ) ^ 5
          let P := ((1 + cstar) * v) ^ 5
          let Q := C₁ * v ^ 100 * Real.exp (-v / 2)
          have hp : 0 ≤ p := pow_nonneg hphiBase 5
          have hq : 0 ≤ q := hUpsNonneg
          have hr : 0 ≤ r := pow_nonneg hUpsBase 5
          have hP : 0 ≤ P := pow_nonneg (by positivity) 5
          have hQ : 0 ≤ Q := by positivity
          have hprod₁ : p * q ≤ P * Q :=
            mul_le_mul hphiPow hUΥ hq hP
          have hprod : (p * q) * r ≤ (P * Q) * 2 ^ 5 :=
            mul_le_mul hprod₁ hupsFactor hr (mul_nonneg hP hQ)
          calc
            E * (p * q * r) ≤ Real.exp (v / 4) * ((P * Q) * 2 ^ 5) :=
              mul_le_mul hE hprod (mul_nonneg (mul_nonneg hp hq) hr)
                (Real.exp_nonneg _)
            _ = Real.exp (v / 4) * ((1 + cstar) * v) ^ 5 *
                (C₁ * v ^ 100 * Real.exp (-v / 2)) * 2 ^ 5 := by dsimp [p, q, r, P, Q]; ring
    have heq : Real.exp (v / 4) * ((1 + cstar) * v) ^ 5 *
        (C₁ * v ^ 100 * Real.exp (-v / 2)) * 2 ^ 5 = A * v ^ 105 * Real.exp (-v / 4) := by
      calc
        _ = 32 * C₁ * (1 + cstar) ^ 5 * v ^ 105 *
            (Real.exp (v / 4) * Real.exp (-v / 2)) := by ring
        _ = 32 * C₁ * (1 + cstar) ^ 5 * v ^ 105 * Real.exp (-v / 4) := by
          rw [← Real.exp_add]
          congr 2
          ring
        _ = A * v ^ 105 * Real.exp (-v / 4) := by rfl
    rw [heq] at hbound
    exact le_of_lt (hbound.trans_lt hsmallU)
  have hU10Exp : E * U ^ 10 ≤ 1 / 2 := by
    have harg : v / 4 - 10 * L₀ ≤ -1 := by linarith [hvL, hLlarge]
    have hpow : U ^ 10 = Real.exp (-10 * L₀) := by
      rw [hUexp, ← Real.exp_nat_mul]
      congr 1
      ring
    calc
      E * U ^ 10 ≤ Real.exp (v / 4) * U ^ 10 :=
        mul_le_mul_of_nonneg_right hE (pow_nonneg hU.le 10)
      _ = Real.exp (v / 4) * Real.exp (-10 * L₀) := by rw [hpow]
      _ = Real.exp (v / 4 - 10 * L₀) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr harg
      _ ≤ 1 / 2 := by
        have htwo : 2 ≤ Real.exp 1 := by
          have hh := Real.add_one_le_exp (1 : ℝ)
          norm_num at hh
          exact hh
        have hinv : (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ :=
          (inv_le_inv₀ (Real.exp_pos 1) (by norm_num)).mpr htwo
        simpa [Real.exp_neg] using hinv
  have hEUΥ : E * (U * Υ) ≤ 1 := by
    calc
      E * (U * Υ) ≤ Real.exp (v / 4) *
          (C₁ * v ^ 100 * Real.exp (-v / 2)) := mul_le_mul hE hUΥ (by positivity)
            (by positivity)
      _ = (C₁ * v ^ 100) *
          (Real.exp (v / 4) * Real.exp (-v / 2)) := by ring
      _ = C₁ * v ^ 100 * Real.exp (-v / 4) := by
        rw [← Real.exp_add]
        congr 2
        ring
      _ ≤ A * v ^ 105 * Real.exp (-v / 4) := by
        have hvpow : v ^ 100 ≤ v ^ 105 := by gcongr; norm_num
        calc
          C₁ * v ^ 100 * Real.exp (-v / 4) ≤ C₁ * v ^ 105 * Real.exp (-v / 4) := by
            have hpow := mul_le_mul_of_nonneg_left hvpow hC₁
            exact mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
          _ ≤ A * v ^ 105 * Real.exp (-v / 4) := by
            have hpow := mul_le_mul_of_nonneg_right hC (pow_nonneg hv0 105)
            exact mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
      _ ≤ 1 := le_trans (le_of_lt hsmallU) (by norm_num)
  have hc₀le : c₀ ≤ 1 := by
    have hhalf : c₀ ≤ 1 / 2 := by
      calc
        c₀ = 1 * c₀ := by ring
        _ ≤ E * c₀ := mul_le_mul_of_nonneg_right hEge hc0nonneg
        _ ≤ 1 / 2 := hC₀Exp
    exact hhalf.trans (by norm_num)
  refine ⟨?_, ?_, hc₀le⟩
  · calc
      E * (c₀ + U ^ 10) = E * c₀ + E * U ^ 10 := by ring
      _ ≤ 1 / 2 + 1 / 2 := add_le_add hC₀Exp hU10Exp
      _ = 1 := by norm_num
  · simpa [mul_assoc, hEshape] using hEUΥ

end YangMillsGlobal.Proofs
