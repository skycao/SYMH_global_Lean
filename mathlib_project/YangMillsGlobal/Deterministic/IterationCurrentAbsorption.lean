/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import YangMillsGlobal.Frozen.Section5.HiggsFourDissipation
public import YangMillsGlobal.Frozen.Section5.HiggsCurrentForceNorm
public import YangMillsGlobal.Frozen.Setting.TorusProj

import YangMillsGlobal.Deterministic.DecreaseEnergy
import YangMillsGlobal.Deterministic.HiggsEvolution
import YangMillsGlobal.Heat.KernelUniqueness

/-! # Higgs current absorption for the deterministic iteration -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (#103; le:iteration_deterministic_bounds_mid4, L7512–7564).
The two replaced Higgs current norms are finite, and their weighted sum of squares is bounded
by `ε` times the large Higgs norm drop plus a multiple of `t ^ (-1 + κ)`. -/
theorem exists_iterationCurrentAbsorption_of_prefixBounds_internal (S : YMHSetting n 𝔤 V)
    {γ₁ a κ ε Kerr : ℝ} (hγ : 4 < γ₁) (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (hγgain : 10 * a ≤ (γ₁ - 4) / 5) (hsmall : 10 * a + 4 / 5 + κ ≤ 1)
    (herr : 10 * a + κ ≤ γ₁ - 4) (hε : 0 < ε) (hKerr : 0 ≤ Kerr) :
    ∃ K > (0 : ℝ), ∀ {t : ℝ}, t ∈ Ioc 0 1 →
      ∀ {B C : ℝ → Torus2 → OneFormVal 𝔤} {H h : ℝ → Torus2 → V} {h₀ : Torus2 → V},
      ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => (B + C) q.1 (torusProj q.2))
        (Ioc 0 t ×ˢ univ) →
      ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => h q.1 (torusProj q.2)) (Ioc 0 t ×ˢ univ) →
      eLpNorm h₀ 4 volume < ⊤ → eLpNorm (h t) 4 volume ≤ eLpNorm h₀ 4 volume →
      IntegrableOn (fun s => ∫ x : Torus2, ‖h s x‖ ^ 2 *
        (∑ j : Fin 2, ‖covD (higgsAct S) ((B + C) s) j (h s) x‖ ^ 2)) (Ioc 0 t) →
      let X₀ := (eLpNorm h₀ 4 volume).toReal
      let Xt := (eLpNorm (h t) 4 volume).toReal
      let Δ₄ := X₀ ^ γ₁ - Xt ^ γ₁
      let G := higgsFourDissipation S t (B + C) h
      γ₁ * Xt ^ (γ₁ - 4) * G ≤ Δ₄ → 4 * G ≤ X₀ ^ (4 : ℝ) →
      let N := fun (p : ℝ≥0∞) (b : ℝ) (u : ℝ → Torus2 → V) =>
        weightedDerivativeMixedNorm (oneFormAct S.bracket) B t p 2 (fun s => s ^ b)
          (fun s => deterministicHiggsCurrent S ((B + C) s) (u s)) 0
      (∀ (p : ℝ≥0∞) (b : ℝ), (p = 1 ∧ b = 0) ∨ (p = 2 ∧ b = 1 / 2) →
        N p b H ≤ N p b h + ENNReal.ofReal (Kerr * t ^ ((γ₁ - 4) / 2))) →
      N 1 0 H < ⊤ ∧ N 2 (1 / 2) H < ⊤ ∧
        t ^ (-1 - 10 * a) * ((N 1 0 H).toReal ^ 2 + (N 2 (1 / 2) H).toReal ^ 2) ≤
          ε * Δ₄ + K * t ^ (-1 + κ) := by
  obtain ⟨M, hM, hcurrent⟩ := higgsCurrent_timeNorms_sq_le_dissipation S
  have hM₂ : 0 < 2 * M := by positivity
  obtain ⟨D, hD, habsorb⟩ := dissipation_absorb_core hγ ha hκ hγgain hsmall
    (div_pos hε hM₂)
  refine ⟨2 * M * D + 4 * Kerr ^ 2 + 1, by positivity, ?_⟩
  intro t ht B C H h h₀ hA hh hh₀ hdrop hint X₀ Xt Δ₄ G hdiss hquartic N hreplace
  let density (s : ℝ) (x : Torus2) := ‖h s x‖ ^ 2 *
    (∑ j : Fin 2, ‖covD (higgsAct S) ((B + C) s) j (h s) x‖ ^ 2)
  have hDensity₀ (s : ℝ) (x : Torus2) : 0 ≤ density s x :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hG₀ : 0 ≤ G := integral_nonneg fun s => integral_nonneg (hDensity₀ s)
  -- The smooth lifts make each spatial density integrable. The prefix bound supplies
  -- the time integrability up to the singular initial endpoint.
  have hIntegral : (∫⁻ s in Ioc 0 t, ∫⁻ x, ENNReal.ofReal (density s x)) = ENNReal.ofReal G := by
    calc
      _ = ∫⁻ s in Ioc 0 t, ENNReal.ofReal (∫ x, density s x) := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        have hAs := contDiff_torus_slice_of_contDiffOn_lift (f := B + C) hA hs
        have hhs := contDiff_torus_slice_of_contDiffOn_lift (f := h) hh hs
        have hc (j : Fin 2) : Continuous (covD (higgsAct S) ((B + C) s) j (h s)) :=
          continuous_of_continuous_comp_torusProj
            (contDiff_covD_comp_torusProj (higgsAct S) (m := 0) (hAs.of_le (by simp))
              (by simpa using hhs) j).continuous
        have hhs' : Continuous (h s) := continuous_of_continuous_comp_torusProj hhs.continuous
        have hDensity : Continuous (density s) := by
          dsimp only [density]
          simp only [Fin.sum_univ_two]
          exact (hhs'.norm.pow 2).mul (((hc 0).norm.pow 2).add ((hc 1).norm.pow 2))
        exact (ofReal_integral_eq_lintegral_ofReal (integrable_torus_of_continuous hDensity)
          (ae_of_all _ (hDensity₀ s))).symm
      _ = _ := (ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun s => integral_nonneg (hDensity₀ s))).symm
  have hNorm (p : ℝ≥0∞) (b : ℝ) (u : ℝ → Torus2 → V) :
      N p b u = eLpNorm (fun s => eLpNorm
        (fun x => s ^ b • deterministicHiggsCurrent S ((B + C) s) (u s) x) 2 volume)
        p (volume.restrict (Ioc 0 t)) := by
    simp only [N, weightedDerivativeMixedNorm, covariantDerivativeWords, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, weightedWordMixedNorm,
      covariantDerivativeWord]
  have hL1 : N 1 0 h = eLpNorm (fun s => eLpNorm
      (deterministicHiggsCurrent S ((B + C) s) (h s)) 2 volume) 1 (volume.restrict (Ioc 0 t)) := by
    simp only [hNorm, Real.rpow_zero, one_smul]
  have hL2 : N 2 (1 / 2) h = eLpNorm (fun s => eLpNorm
      (fun x => Real.sqrt s • deterministicHiggsCurrent S ((B + C) s) (h s) x) 2 volume)
      2 (volume.restrict (Ioc 0 t)) := by
    simp only [hNorm, Real.sqrt_eq_rpow]
  have hN : N 1 0 h ^ 2 + N 2 (1 / 2) h ^ 2 ≤ ENNReal.ofReal (M * t * G) := by
    rw [hL1, hL2, ENNReal.ofReal_mul (mul_nonneg hM.le ht.1.le), ← hIntegral]
    exact hcurrent ht.1 hA hh
  have hNfinite : N 1 0 h < ⊤ ∧ N 2 (1 / 2) h < ⊤ := by
    simpa using hN.trans_lt ENNReal.ofReal_lt_top
  have hNreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hN
  rw [ENNReal.toReal_add (ENNReal.pow_ne_top hNfinite.1.ne) (ENNReal.pow_ne_top hNfinite.2.ne),
    ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hM.le ht.1.le) hG₀)] at hNreal
  let R := Kerr * t ^ ((γ₁ - 4) / 2)
  have hR : 0 ≤ R := mul_nonneg hKerr (Real.rpow_nonneg ht.1.le _)
  have hReplace {p : ℝ≥0∞} {b : ℝ} (hpair : (p = 1 ∧ b = 0) ∨ (p = 2 ∧ b = 1 / 2))
      (hfinite : N p b h < ⊤) :
      N p b H < ⊤ ∧ (N p b H).toReal ^ 2 ≤ 2 * ((N p b h).toReal ^ 2 + R ^ 2) := by
    have hupper : N p b h + ENNReal.ofReal R < ⊤ :=
      ENNReal.add_lt_top.mpr ⟨hfinite, ENNReal.ofReal_lt_top⟩
    have hle := hreplace p b hpair
    change N p b H ≤ N p b h + ENNReal.ofReal R at hle
    have hreal := ENNReal.toReal_mono hupper.ne hle
    rw [ENNReal.toReal_add hfinite.ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hR] at hreal
    exact ⟨hle.trans_lt hupper, (pow_le_pow_left₀ ENNReal.toReal_nonneg hreal 2).trans add_sq_le⟩
  obtain ⟨hH₁, hH₁sq⟩ := hReplace (Or.inl ⟨rfl, rfl⟩) hNfinite.1
  obtain ⟨hH₂, hH₂sq⟩ := hReplace (Or.inr ⟨rfl, rfl⟩) hNfinite.2
  refine ⟨hH₁, hH₂, ?_⟩
  have hSum : (N 1 0 H).toReal ^ 2 + (N 2 (1 / 2) H).toReal ^ 2 ≤
      2 * M * t * G + 4 * R ^ 2 := by
    linarith only [hH₁sq, hH₂sq, hNreal]
  have hTime : t ^ (-1 - 10 * a) * t = t ^ (-10 * a) := by
    calc
      _ = t ^ (-1 - 10 * a) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add ht.1, show -1 - 10 * a + 1 = -10 * a by ring]
  have hErr : t ^ (-1 - 10 * a) * R ^ 2 ≤ Kerr ^ 2 * t ^ (-1 + κ) := by
    calc
      _ = Kerr ^ 2 * t ^ (-1 - 10 * a + (γ₁ - 4)) := by
        dsimp only [R]
        rw [mul_pow, mul_left_comm, pow_two (t ^ ((γ₁ - 4) / 2)), ← Real.rpow_add ht.1,
          show (γ₁ - 4) / 2 + (γ₁ - 4) / 2 = γ₁ - 4 by ring, ← Real.rpow_add ht.1]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith only [herr])) (sq_nonneg Kerr)
  have hcore := habsorb t X₀ Xt G ht.1 ht.2 ENNReal.toReal_nonneg
    (ENNReal.toReal_mono hh₀.ne hdrop) hG₀ hdiss hquartic
  have hCoeff : 2 * M * (ε / (2 * M)) = ε := by
    rw [mul_comm, div_mul_cancel₀ _ hM₂.ne']
  calc
    _ ≤ t ^ (-1 - 10 * a) * (2 * M * t * G + 4 * R ^ 2) :=
      mul_le_mul_of_nonneg_left hSum (Real.rpow_nonneg ht.1.le _)
    _ = 2 * M * (t ^ (-10 * a) * G) + 4 * (t ^ (-1 - 10 * a) * R ^ 2) := by
      rw [← hTime]
      ring
    _ ≤ 2 * M * (ε / (2 * M) * Δ₄ + D * t ^ (-1 + κ)) + 4 * (Kerr ^ 2 * t ^ (-1 + κ)) :=
      add_le_add (mul_le_mul_of_nonneg_left hcore hM₂.le)
        (mul_le_mul_of_nonneg_left hErr (by norm_num))
    _ = ε * Δ₄ + (2 * M * D + 4 * Kerr ^ 2) * t ^ (-1 + κ) := by
      rw [mul_add, ← mul_assoc (2 * M), hCoeff]
      ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (Real.rpow_nonneg ht.1.le _))

end YangMillsGlobal.Proofs

end
