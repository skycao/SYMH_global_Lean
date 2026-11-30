/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import YangMillsGlobal.Frozen.Heat.CovLap
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagation
public import YangMillsGlobal.Frozen.Initial.CovHolderNorm
public import YangMillsGlobal.Frozen.Initial.IsYMFlowFrom
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.DyadicCutoffN
public import YangMillsGlobal.Frozen.Local.DyadicDuhamel
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Local.SolNorm
public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.Params.RoughDataWeightOf
public import YangMillsGlobal.Frozen.Section5.DeterministicConnectionForce
public import YangMillsGlobal.Frozen.Section5.DeterministicContinuityNorm
public import YangMillsGlobal.Frozen.Section5.DeterministicHiggsOperator
public import YangMillsGlobal.Frozen.Section5.HiggsAct
public import YangMillsGlobal.Frozen.Section5.HiggsCube
public import YangMillsGlobal.Frozen.Section5.IsDeterministicSystemSol
public import YangMillsGlobal.Frozen.Section5.IsHiggsDataSplit

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.LocalTheory.DeterministicConnectionBlocks
import YangMillsGlobal.LocalTheory.DeterministicHiggsBlocks
import YangMillsGlobal.LocalTheory.DeterministicLinearBlock
import YangMillsGlobal.LocalTheory.DeterministicWitness
import YangMillsGlobal.LocalTheory.SolutionNorms

/-!
# Solution norms of the deterministic components

The deterministic witness and the linear and Duhamel block estimates give the two
solution-norm bounds of TeX L9360–9371 for the blocks of L7903–7914. The time powers
in L9384–9506 absorb the extra factors of the initial-data norms.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem eventually_deterministicSolutionNorms_weights {γ₀ : ℝ} (hγ₀ : 2 < γ₀) :
    ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      0 ≤ deltaLossOf ϰ ∧ 0 ≤ 1 - kappaOf ϰ - 3 * deltaLossOf ϰ - 2 * γ₀⁻¹ := by
  have hInv : γ₀⁻¹ < 1 / 2 := by
    simpa using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2) hγ₀
  have hpos : ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), 0 < ϰ := self_mem_nhdsWithin
  have hcap : ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ϰ < min 1 ((1 - 2 * γ₀⁻¹) / 5) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min zero_lt_one (by linarith)))
  filter_upwards [hpos, hcap] with ϰ hϰ hcap
  obtain ⟨hOne, hSmall⟩ := lt_min_iff.mp hcap
  have hκ : kappaOf ϰ ≤ ϰ := pow_le_of_le_one hϰ.le hOne.le (by decide)
  have hδ : deltaLossOf ϰ ≤ ϰ := pow_le_of_le_one hϰ.le hOne.le (by decide)
  exact ⟨pow_nonneg hϰ.le _, by linarith only [hϰ, hSmall, hκ, hδ]⟩

private theorem deterministicSolutionNorms_choose_positive {P : Prop} {Q : ℝ → Prop}
    (h : P → ∃ K : ℝ, 0 < K ∧ Q K) :
    ∃ K : ℝ, 0 < K ∧ (P → Q K) := by
  by_cases hp : P
  · obtain ⟨K, hK, hQ⟩ := h hp
    exact ⟨K, hK, fun _ => hQ⟩
  · exact ⟨1, zero_lt_one, fun hP => (hp hP).elim⟩

private theorem deterministicSolutionNorms_absorb {T κ δ g K a : ℝ}
    (hT : 0 < T) (hT₁ : T ≤ 1) (hδ : 0 ≤ δ) (hpar : 0 ≤ 1 - κ - 3 * δ - 2 * g)
    (hK : 0 ≤ K) (ha : 0 ≤ a) (hdata : a ≤ 2 * T ^ (-g)) :
    let b := T ^ (-δ)
    let s := K * b * T ^ (1 / 2 - κ) * a ^ 2
    let h := K * b * a
    (T ^ (1 / 2 : ℝ) *
        (s * h + T ^ (1 / 2 : ℝ) * s ^ 2 * h + T ^ (1 / 2 - κ) * h ^ 3) ≤
      (4 * K ^ 2 + 20 * K ^ 3) * a) ∧
    (T ^ κ * s ^ 2 + T ^ (1 / 2 + κ) * s ^ 3 + h ^ 2 + T ^ (1 / 2 : ℝ) * s * h ^ 2 ≤
      (5 * K ^ 2 + 20 * K ^ 3) * (b ^ 2 * a ^ 2)) := by
  intro b s h
  have hp (e : ℝ) : 0 ≤ T ^ e := Real.rpow_nonneg hT.le _
  have hb : 1 ≤ b := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hT hT₁ (neg_nonpos.mpr hδ)
  have hb₀ : 0 ≤ b := zero_le_one.trans hb
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have hmul (e : ℝ) (m : ℕ) : (T ^ e) ^ m = T ^ (e * m) := by
    rw [Real.rpow_mul hT.le, Real.rpow_natCast]
  have hhalf : T ^ (1 / 2 : ℝ) * T ^ (1 / 2 - κ) = T ^ (1 - κ) := by
    rw [← Real.rpow_add hT]
    congr 1
    ring
  have hsq : T ^ κ * (T ^ (1 / 2 - κ)) ^ 2 = T ^ (1 - κ) := by
    rw [hmul, ← Real.rpow_add hT]
    congr 1
    push_cast
    ring
  let z := T ^ (1 - κ) * a ^ 2
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hz₃ : z * b ^ 3 ≤ 4 := by
    calc
      z * b ^ 3 ≤ (T ^ (1 - κ) * (2 * T ^ (-g)) ^ 2) * b ^ 3 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hdata 2) (hp _)) (pow_nonneg hb₀ _)
      _ = 4 * (T ^ (1 - κ) * (T ^ (-δ)) ^ 3 * (T ^ (-g)) ^ 2) := by
        dsimp [b]
        ring
      _ = 4 * T ^ (1 - κ - 3 * δ - 2 * g) := by
        rw [hmul, hmul, ← Real.rpow_add hT, ← Real.rpow_add hT]
        congr 2
        push_cast
        ring
      _ ≤ 4 := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (Real.rpow_le_one hT.le hT₁ hpar) (by norm_num : 0 ≤ (4 : ℝ))
  have hz_le (m : ℕ) (hm : m ≤ 3) : z * b ^ m ≤ 4 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb hm) hz).trans hz₃
  have hz₀ : z ≤ 4 := by simpa only [pow_zero, mul_one] using hz_le 0 (by decide)
  have hz₁ : z * b ≤ 4 := by simpa only [pow_one] using hz_le 1 (by decide)
  have hts : T ^ (1 / 2 : ℝ) * s ≤ 4 * K := by
    calc
      _ = K * (z * b) := by
        dsimp [s, z]
        rw [← hhalf]
        ring
      _ ≤ _ := by simpa only [mul_comm 4 K] using mul_le_mul_of_nonneg_left hz₁ hK
  have hhiggs₁ : T ^ (1 / 2 : ℝ) * s * h ≤ 4 * K ^ 2 * a := by
    calc
      _ = (K ^ 2 * a) * (z * b ^ 2) := by
        dsimp [s, h, z]
        rw [← hhalf]
        ring
      _ ≤ (K ^ 2 * a) * 4 :=
        mul_le_mul_of_nonneg_left (hz_le 2 (by decide)) (by positivity)
      _ = _ := by ring
  have hhiggs₂ : T ^ (1 / 2 : ℝ) * (T ^ (1 / 2 : ℝ) * s ^ 2 * h) ≤ 16 * K ^ 3 * a := by
    calc
      _ = (T ^ (1 / 2 : ℝ) * s) * (T ^ (1 / 2 : ℝ) * s * h) := by ring
      _ ≤ (4 * K) * (4 * K ^ 2 * a) :=
        mul_le_mul hts hhiggs₁ (by positivity) (by positivity)
      _ = _ := by ring
  have hhiggs₃ : T ^ (1 / 2 : ℝ) * (T ^ (1 / 2 - κ) * h ^ 3) ≤ 4 * K ^ 3 * a := by
    calc
      _ = (K ^ 3 * a) * (z * b ^ 3) := by
        dsimp [h, z]
        rw [← hhalf]
        ring
      _ ≤ (K ^ 3 * a) * 4 := mul_le_mul_of_nonneg_left hz₃ (by positivity)
      _ = _ := by ring
  have hconn₁ : T ^ κ * s ^ 2 ≤ 4 * K ^ 2 * (b ^ 2 * a ^ 2) := by
    calc
      _ = (K ^ 2 * (b ^ 2 * a ^ 2)) * z := by
        dsimp [s, z]
        rw [← hsq]
        ring
      _ ≤ (K ^ 2 * (b ^ 2 * a ^ 2)) * 4 := mul_le_mul_of_nonneg_left hz₀ (by positivity)
      _ = _ := by ring
  have hconn₂ : T ^ (1 / 2 + κ) * s ^ 3 ≤ 16 * K ^ 3 * (b ^ 2 * a ^ 2) := by
    calc
      _ = (T ^ (1 / 2 : ℝ) * s) * (T ^ κ * s ^ 2) := by rw [Real.rpow_add hT]; ring
      _ ≤ (4 * K) * (4 * K ^ 2 * (b ^ 2 * a ^ 2)) :=
        mul_le_mul hts hconn₁ (by positivity) (by positivity)
      _ = _ := by ring
  have hh_sq : h ^ 2 = K ^ 2 * (b ^ 2 * a ^ 2) := by dsimp [h]; ring
  have hconn₄ : T ^ (1 / 2 : ℝ) * s * h ^ 2 ≤ 4 * K ^ 3 * (b ^ 2 * a ^ 2) := by
    calc
      _ ≤ (4 * K) * h ^ 2 := mul_le_mul_of_nonneg_right hts (sq_nonneg h)
      _ = _ := by rw [hh_sq]; ring
  constructor
  · rw [mul_add, mul_add, ← mul_assoc _ s h]
    refine (add_le_add (add_le_add hhiggs₁ hhiggs₂) hhiggs₃).trans_eq ?_
    ring
  · refine (add_le_add (add_le_add (add_le_add hconn₁ hconn₂) hh_sq.le) hconn₄).trans_eq ?_
    ring

/-- Internal (N-L5 assembly target). The S32-M text of `local:prop-higgsdet-sdet` (TeX L9360–9371),
character for character apart from the name. Proved from N-L1, N-L1★, N-L2, N-L3, N-L4. -/
theorem deterministic_components_solution_norms_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ in 𝓝[>] (2 : ℝ), ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∀ χ ∈ dyadicCutoffClass, ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128),
        ∀ α η : ℝ, α ∈ Icc (0 : ℝ) 2 → η ≤ 0 → ∃ K : ℝ, 0 < K ∧
          ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
            {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V}
            {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
            {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
            0 < T → T ≤ T₀ → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
            lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
            IsCovHeatKernelCurv S S.bracket T B q →
            IsCovHeatKernel (higgsAct S) T B p →
            IsHiggsDataSplit (rOf ϰ) H₀ h₀ Hrough₀ →
            let κ := kappaOf ϰ
            let A := eLpNorm h₀ (ENNReal.ofReal (rOf ϰ)) volume
            let R := covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀
            max A R ≤ ENNReal.ofReal (T ^ (-γ₀⁻¹)) →
            ∃ (C : ℝ → Torus2 → OneFormVal 𝔤) (H : ℝ → Torus2 → V),
              IsDeterministicSystemSol S T B C H H₀ ∧
              deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤ ∧
              deterministicContinuityNorm (higgsAct S) B T κ H < ⊤ ∧
              (α + η ≤ 1 - 2 * κ →
                solNorm (oneFormAct S.bracket) B T α η
                    (fun j : ℕ => dyadicDuhamel q χ ((2 : ℝ) ^ j)
                      (fun t => deterministicConnectionForce S (B t) (C t) (H t))) ≤
                  ENNReal.ofReal K * ENNReal.ofReal (T ^ (-3 * deltaLossOf ϰ)) *
                    ENNReal.ofReal (T ^ ((1 - α - η - 2 * κ) / 2)) * (A + R) ^ 2) ∧
              (∃ v : ℝ → Torus2 → V,
                IsCovHeatPropagation (higgsAct S) (roughDataWeightOf ϰ) T B H₀ v) ∧
              ∀ v : ℝ → Torus2 → V,
                IsCovHeatPropagation (higgsAct S) (roughDataWeightOf ϰ) T B H₀ v →
                α + η ≤ -κ →
                solNorm (higgsAct S) B T α η
                    (fun (j : ℕ) (t : ℝ) (x : Torus2) =>
                      dyadicCutoffN χ ((2 : ℝ) ^ j) t • v t x +
                        dyadicDuhamel p χ ((2 : ℝ) ^ j) (fun s y =>
                          deterministicHiggsOperator S (B s) (C s) (H s) y -
                            covLap (higgsAct S) (B s) (H s) y - higgsCube (H s y)) t x) ≤
                  ENNReal.ofReal K * ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) *
                    ENNReal.ofReal (T ^ (-(α + η + κ) / 2)) * (A + R) := by
  filter_upwards [solNorm_cutoff_covHeatPropagation_le S, solNorm_dyadicDuhamel_higgsForce_le S,
    solNorm_dyadicDuhamel_connectionForce_le S,
    exists_deterministicSystemSol_norms_le_of_assumptions S, eventually_ge_atTop (0 : ℝ)] with
    C₀ hLinear hHiggs hConn hWitness hC₀
  filter_upwards [hWitness, self_mem_nhdsWithin (a := (2 : ℝ)) (s := Ioi 2)] with γ₀ hWitness hγ₀
  filter_upwards [hLinear, hHiggs, hConn, hWitness, exists_isCovHeatPropagation_roughDataWeight S,
    eventually_deterministicSolutionNorms_weights hγ₀] with
    ϰ hLinear hHiggs hConn hWitness hProp hpar
  obtain ⟨hδ, hpar⟩ := hpar
  obtain ⟨T₀, hT₀, K₄, hK₄, hWitness⟩ := hWitness
  intro χ hχ
  refine ⟨T₀, hT₀, ?_⟩
  intro α η hα hη
  obtain ⟨K₁, hK₁, hLinear⟩ := deterministicSolutionNorms_choose_positive (hLinear χ hχ α η hη)
  obtain ⟨K₂, hK₂, hHiggs⟩ := deterministicSolutionNorms_choose_positive (hHiggs χ hχ α η hα hη)
  obtain ⟨K₃, hK₃, hConn⟩ := deterministicSolutionNorms_choose_positive (hConn χ hχ α η hα hη)
  let K_h := 4 * K₄ ^ 2 + 20 * K₄ ^ 3
  let K_c := 5 * K₄ ^ 2 + 20 * K₄ ^ 3
  have hK_h : 0 ≤ K_h := by dsimp [K_h]; positivity
  have hK_c : 0 ≤ K_c := by dsimp [K_c]; positivity
  let K := K₁ + K₂ * K_h + K₃ * K_c
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro T A₀ B H₀ Hrough₀ h₀ q p hT hTT₀ hB hLoss hq hp hSplit κ A R hData
  have hT₁₂₈ : T ≤ 1 / 128 := hTT₀.trans hT₀.2
  have hT₁ : T ≤ 1 := hT₁₂₈.trans (by norm_num)
  have hLossFinite := hLoss.trans_lt ENNReal.ofReal_lt_top
  have hR : R < ⊤ := ((le_max_right A R).trans hData).trans_lt ENNReal.ofReal_lt_top
  have hA : A < ⊤ := ((le_max_left A R).trans hData).trans_lt ENNReal.ofReal_lt_top
  have hSum : A + R ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hA.ne, hR.ne⟩
  obtain ⟨C, H, hSol, hNS, hNh⟩ := hWitness hT hTT₀ hB hLoss hSplit hData
  let NS := deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C
  let Nh := deterministicContinuityNorm (higgsAct S) B T κ H
  let a := (A + R).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have ha_rep : ENNReal.ofReal a = A + R := ENNReal.ofReal_toReal hSum
  have ha_data : a ≤ 2 * T ^ (-γ₀⁻¹) := by
    have h (X : ℝ≥0∞) (hX : X ≤ ENNReal.ofReal (T ^ (-γ₀⁻¹))) :
        X.toReal ≤ T ^ (-γ₀⁻¹) := by
      simpa only [ENNReal.toReal_ofReal (Real.rpow_nonneg hT.le _)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hX
    rw [show a = A.toReal + R.toReal from ENNReal.toReal_add hA.ne hR.ne, two_mul]
    exact add_le_add (h A ((le_max_left _ _).trans hData)) (h R ((le_max_right _ _).trans hData))
  let b := T ^ (-deltaLossOf ϰ)
  let s := K₄ * b * T ^ (1 / 2 - κ) * a ^ 2
  let h := K₄ * b * a
  have hb : 0 ≤ b := Real.rpow_nonneg hT.le _
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have hS : NS ≤ ENNReal.ofReal s := by
    simpa (disch := positivity) only
      [s, b, ENNReal.ofReal_mul, ENNReal.ofReal_pow, ha_rep] using hNS
  have hH : Nh ≤ ENNReal.ofReal h := by
    simpa (disch := positivity) only [h, b, ENNReal.ofReal_mul, ha_rep] using hNh
  obtain ⟨hAbsHiggs, hAbsConn⟩ :=
    deterministicSolutionNorms_absorb hT hT₁ hδ hpar hK₄.le ha ha_data
  have hHiggsForce :
      ENNReal.ofReal (T ^ (1 / 2 : ℝ)) *
        (NS * Nh + ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * NS ^ 2 * Nh +
          ENNReal.ofReal (T ^ (1 / 2 - κ)) * Nh ^ 3) ≤ ENNReal.ofReal K_h * (A + R) := by
    calc
      _ ≤ ENNReal.ofReal (T ^ (1 / 2 : ℝ) *
            (s * h + T ^ (1 / 2 : ℝ) * s ^ 2 * h + T ^ (1 / 2 - κ) * h ^ 3)) := by
        simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_add, ENNReal.ofReal_pow]
        gcongr
      _ ≤ _ := by
        simpa (disch := positivity) only
          [ENNReal.ofReal_mul, ha_rep] using ENNReal.ofReal_le_ofReal hAbsHiggs
  have hConnForce :
      ENNReal.ofReal (T ^ κ) * NS ^ 2 + ENNReal.ofReal (T ^ (1 / 2 + κ)) * NS ^ 3 + Nh ^ 2 +
          ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * NS * Nh ^ 2 ≤
        ENNReal.ofReal K_c * ((ENNReal.ofReal b) ^ 2 * (A + R) ^ 2) := by
    calc
      _ ≤ ENNReal.ofReal (T ^ κ * s ^ 2 + T ^ (1 / 2 + κ) * s ^ 3 + h ^ 2 +
            T ^ (1 / 2 : ℝ) * s * h ^ 2) := by
        simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_add, ENNReal.ofReal_pow]
        gcongr
      _ ≤ _ := by
        simpa (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_pow, ha_rep] using
          ENNReal.ofReal_le_ofReal hAbsConn
  refine ⟨C, H, hSol, hS.trans_lt ENNReal.ofReal_lt_top, hH.trans_lt ENNReal.ofReal_lt_top,
    ?_, hProp hC₀ hT hT₁ hB hLossFinite hSplit hR, ?_⟩
  · intro hαη
    let W := ENNReal.ofReal (T ^ ((1 - α - η - 2 * κ) / 2))
    calc
      _ ≤ ENNReal.ofReal K₃ * lossFactor S C₀ ϰ T B * W *
            (ENNReal.ofReal (T ^ κ) * NS ^ 2 + ENNReal.ofReal (T ^ (1 / 2 + κ)) * NS ^ 3 +
              Nh ^ 2 + ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * NS * Nh ^ 2) :=
        hConn hαη hT hT₁₂₈ hB hq hp hSol
      _ ≤ ENNReal.ofReal K₃ * ENNReal.ofReal b * W *
            (ENNReal.ofReal K_c * ((ENNReal.ofReal b) ^ 2 * (A + R) ^ 2)) := by
        gcongr
      _ = ENNReal.ofReal (K₃ * K_c) * ENNReal.ofReal (T ^ (-3 * deltaLossOf ϰ)) *
            W * (A + R) ^ 2 := by
        have hb₃ : b ^ 3 = T ^ (-3 * deltaLossOf ϰ) := by
          dsimp only [b]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]
          congr 1
          push_cast
          ring
        rw [← hb₃, ENNReal.ofReal_pow hb, ENNReal.ofReal_mul hK₃.le]
        ring
      _ ≤ _ := by
        have hK_c_le : K₃ * K_c ≤ K := le_add_of_nonneg_left (by positivity)
        gcongr
  · intro v hv hαη
    let W := ENNReal.ofReal (T ^ (-(α + η + κ) / 2))
    let lin := fun (j : ℕ) (t : ℝ) (x : Torus2) => dyadicCutoffN χ ((2 : ℝ) ^ j) t • v t x
    let duh := fun (j : ℕ) (t : ℝ) (x : Torus2) =>
      dyadicDuhamel p χ ((2 : ℝ) ^ j) (fun s y =>
        deterministicHiggsOperator S (B s) (C s) (H s) y -
          covLap (higgsAct S) (B s) (H s) y - higgsCube (H s y)) t x
    have hLin : solNorm (higgsAct S) B T α η lin ≤ ENNReal.ofReal K₁ * ENNReal.ofReal b *
        W * (A + R) :=
      (hLinear hαη hT hT₁₂₈ hB hLossFinite.ne hSplit hR hv).trans (by gcongr)
    have hDuh : solNorm (higgsAct S) B T α η duh ≤ ENNReal.ofReal (K₂ * K_h) *
        ENNReal.ofReal b * W * (A + R) := by
      calc
        _ ≤ ENNReal.ofReal K₂ * lossFactor S C₀ ϰ T B * W *
              (ENNReal.ofReal (T ^ (1 / 2 : ℝ)) *
                (NS * Nh + ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * NS ^ 2 * Nh +
                  ENNReal.ofReal (T ^ (1 / 2 - κ)) * Nh ^ 3)) := by
          simpa only [mul_assoc] using hHiggs hαη hT hT₁₂₈ hB hq hp hSol
        _ ≤ ENNReal.ofReal K₂ * ENNReal.ofReal b * W * (ENNReal.ofReal K_h * (A + R)) := by
          gcongr
        _ = _ := by rw [ENNReal.ofReal_mul hK₂.le]; ring
    calc
      _ ≤ solNorm (higgsAct S) B T α η lin + solNorm (higgsAct S) B T α η duh :=
        solNorm_add_le α η lin duh
      _ ≤ _ := add_le_add hLin hDuh
      _ = ENNReal.ofReal (K₁ + K₂ * K_h) * ENNReal.ofReal b * W * (A + R) := by
        rw [ENNReal.ofReal_add hK₁.le (mul_nonneg hK₂.le hK_h)]
        ring
      _ ≤ _ := by
        have hK_h_le : K₁ + K₂ * K_h ≤ K := le_add_of_nonneg_right (by positivity)
        gcongr

end YangMillsGlobal.Proofs

end
