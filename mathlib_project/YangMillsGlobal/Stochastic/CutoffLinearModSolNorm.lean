/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffLinearModSolNormTwo

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Semicontinuity.Basic
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.LocalTheory.SpaceTimeWordCalculus
import YangMillsGlobal.LocalTheory.WeightedSpaces
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
import YangMillsGlobal.Stochastic.WickBandSum

/-! # The modified linear block and its cutoff control -/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

variable {n : ℕ} {𝔤 V Ω : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}

private theorem rpow_neg_le_one_endpoint {x a l u : ℝ} (hx : 0 < x) (hl : l ≤ a) (hu : a ≤ u) :
    x ^ (-a) ≤ x ^ (-l) ∨ x ^ (-a) ≤ x ^ (-u) := by
  rcases le_total 1 x with h | h
  · exact Or.inl (Real.rpow_le_rpow_of_exponent_le h (neg_le_neg hl))
  · exact Or.inr (Real.rpow_le_rpow_of_exponent_ge hx h (neg_le_neg hu))

/-- Internal. The norm of a weighted time primitive at an intermediate exponent is
bounded by the sum of its weighted endpoint norms. -/
theorem weighted_timeHolderLrENorm_le_endpoints
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N a l u c : ℝ} (hN : 0 < N) (hl : l ≤ a) (hu : a ≤ u)
    (T : ℝ) (r : ℝ≥0∞) (g : ℝ → Torus2 → E) :
    ENNReal.ofReal (N ^ (-a + c)) * timeHolderLrENorm T (1 + a / 2) r g ≤
      ENNReal.ofReal (N ^ (-l + c)) * timeHolderLrENorm T (1 + l / 2) r g +
        ENNReal.ofReal (N ^ (-u + c)) * timeHolderLrENorm T (1 + u / 2) r g := by
  let W (b : ℝ) := ENNReal.ofReal (N ^ (-b + c))
  let P₀ := ⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (g t) r volume
  let Q (b : ℝ) := ⨆ s ∈ Icc (0 : ℝ) T, ⨆ t ∈ Ioc s T,
    eLpNorm (g t - g s) r volume / ENNReal.ofReal ((t - s) ^ (1 + b / 2))
  have hW (b : ℝ) : W b = ENNReal.ofReal (N ^ c * N ^ (-b)) := by
    dsimp only [W]
    rw [add_comm, Real.rpow_add hN]
  have hp : W a * P₀ ≤ W l * P₀ + W u * P₀ := by
    rcases rpow_neg_le_one_endpoint hN hl hu with h | h
    · apply le_add_right
      rw [hW a, hW l]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hN.le c))) le_rfl
    · apply le_add_left
      rw [hW a, hW u]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hN.le c))) le_rfl
  have hq : W a * Q a ≤ W l * Q l + W u * Q u := by
    rw [show W a * Q a = ⨆ s ∈ Icc (0 : ℝ) T, ⨆ t ∈ Ioc s T,
      W a * (eLpNorm (g t - g s) r volume / ENNReal.ofReal ((t - s) ^ (1 + a / 2))) by
      simp only [Q, ENNReal.mul_iSup]]
    refine iSup₂_le fun s hs => iSup₂_le fun t ht => ?_
    let d := t - s
    have hd : 0 < d := sub_pos.mpr ht.1
    let E₀ := eLpNorm (g t - g s) r volume
    let x := N * d ^ (1 / 2 : ℝ)
    have hx : 0 < x := mul_pos hN (Real.rpow_pos_of_pos hd _)
    have hrew (b : ℝ) :
        W b * (E₀ / ENNReal.ofReal (d ^ (1 + b / 2))) =
          ENNReal.ofReal ((N ^ c / d) * x ^ (-b)) * E₀ := by
      calc
        _ = (W b / ENNReal.ofReal (d ^ (1 + b / 2))) * E₀ := by
          simp only [div_eq_mul_inv]
          ac_rfl
        _ = _ := by
          dsimp only [W]
          rw [← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hd _)]
          congr 2
          have he : (1 / 2 : ℝ) * -b = -(b / 2) := by ring
          rw [add_comm (-b), Real.rpow_add hN, Real.rpow_add hd, Real.rpow_one,
            Real.mul_rpow hN.le (Real.rpow_nonneg hd.le _), ← Real.rpow_mul hd.le, he,
            Real.rpow_neg hd.le]
          ring_nf
    have hterm (b : ℝ) :
        W b * (E₀ / ENNReal.ofReal (d ^ (1 + b / 2))) ≤ W b * Q b := by
      refine mul_le_mul' le_rfl ?_
      exact le_iSup_of_le s (le_iSup_of_le hs (le_iSup_of_le t (le_iSup_of_le ht le_rfl)))
    change W a * (E₀ / ENNReal.ofReal (d ^ (1 + a / 2))) ≤ W l * Q l + W u * Q u
    have hmono (b : ℝ) (hb : x ^ (-a) ≤ x ^ (-b)) :
        W a * (E₀ / ENNReal.ofReal (d ^ (1 + a / 2))) ≤ W b * Q b := by
      refine le_trans ?_ (hterm b)
      rw [hrew a, hrew b]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left hb (div_nonneg (Real.rpow_nonneg hN.le c) hd.le))) le_rfl
    rcases rpow_neg_le_one_endpoint hx hl hu with h | h
    · exact (hmono l h).trans le_self_add
    · exact (hmono u h).trans le_add_self
  change W a * (P₀ + Q a) ≤ W l * (P₀ + Q l) + W u * (P₀ + Q u)
  simp only [mul_add]
  exact (add_le_add hp hq).trans_eq (by ac_rfl)

private theorem weighted_timeRegLrENorm_le_endpoints
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N a l u c : ℝ} (hN : 0 < N) (hl : l ≤ a) (hu : a ≤ u) (hneg : u < 0)
    (T : ℝ) (r : ℝ≥0∞) (f : ℝ → Torus2 → E) :
    ENNReal.ofReal (N ^ (-a + c)) * timeRegLrENorm T (a / 2) r f ≤
      ENNReal.ofReal (N ^ (-l + c)) * timeRegLrENorm T (l / 2) r f +
        ENNReal.ofReal (N ^ (-u + c)) * timeRegLrENorm T (u / 2) r f := by
  have ha' : a / 2 < 0 := by linarith
  have hl' : l / 2 < 0 := by linarith
  have hu' : u / 2 < 0 := by linarith
  simp only [timeRegLrENorm, ite_eq_left ha', ite_eq_left hl', ite_eq_left hu']
  split
  · exact weighted_timeHolderLrENorm_le_endpoints hN hl hu T r
      (fun t x => ∫ s in (0 : ℝ)..t, f s x)
  · simp only [ENNReal.mul_top
      (ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hN _)), top_add, le_top]

/-- Internal. The frozen modified block norm is controlled by its spatial term
and the two weighted time-primitive endpoint terms. -/
theorem modSolBlockNorm_le_spatial_add_temporal_endpoints
    {𝔤 E : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (ϰ T α N : ℝ) (hα : α < 0) (hN : 0 < N) (f : ℝ → Torus2 → E) :
    let Ept (a : ℝ) := ⨆ m : Fin 11, ENNReal.ofReal (N ^ (-a + α - (m : ℕ))) *
      ((spaceTimeWords m).map fun w => timeRegLrENorm T (a / 2) (ENNReal.ofReal (rOf ϰ))
        (spaceTimeDerivativeWord act B T f w)).sum
    modSolBlockNorm act B ϰ T α N f ≤ solBlockNorm act B T α 0 N f + (Ept (-1) + Ept α) := by
  intro Ept
  unfold modSolBlockNorm
  refine add_le_add le_rfl (iSup₂_le fun a ha => iSup_le fun m => ?_)
  let r := ENNReal.ofReal (rOf ϰ)
  let W (s : ℝ) := ENNReal.ofReal (N ^ (-s + α - (m : ℕ)))
  let R (s : ℝ) (w : List (Option (Fin 2))) :=
    timeRegLrENorm T (s / 2) r (spaceTimeDerivativeWord act B T f w)
  let L := spaceTimeWords m
  change W a * (L.map (R a)).sum ≤ Ept (-1) + Ept α
  have hWord (w : List (Option (Fin 2))) :
      W a * R a w ≤ W (-1) * R (-1) w + W α * R α w := by
    simp only [W, sub_eq_add_neg, add_assoc]
    exact weighted_timeRegLrENorm_le_endpoints hN ha.1 ha.2 hα T r _
  let e (s : ℝ) (i : Fin 11) := ENNReal.ofReal (N ^ (-s + α - (i : ℕ))) *
    ((spaceTimeWords i).map (R s)).sum
  have hEnd (s : ℝ) : W s * (L.map (R s)).sum ≤ Ept s :=
    le_iSup (e s) m
  calc
    _ = (L.map fun w => W a * R a w).sum := (List.sum_map_mul_left _ _ _).symm
    _ ≤ (L.map fun w => W (-1) * R (-1) w + W α * R α w).sum :=
      List.sum_le_sum fun w _ => hWord w
    _ = W (-1) * (L.map (R (-1))).sum + W α * (L.map (R α)).sum := by
      rw [List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left]
    _ ≤ Ept (-1) + Ept α := add_le_add (hEnd (-1)) (hEnd α)

private theorem cutoffLinear_band_zero (I : Inputs S χ Ω)
    (hχ : χ ∈ dyadicCutoffClass) (hρ : I.ρ ∈ mollifierClass)
    (ϰ : ℝ) (ω : Ω) {m j : ℕ} (hj : m + 2 ≤ j) :
    (I.D ϰ ω m).ansatz.linear j = 0 := by
  funext t x
  rw [cutoffLinear_eq_raw I hχ hρ]
  simp only [cutoffLinearConn, cutoffLinearHiggs,
    cutoffLinearBlock_eq_zero_above_cap _ _ hχ hρ hj, map_zero, add_zero, Pi.zero_apply]

private theorem cutoffLinear_band_plateau (I : Inputs S χ Ω)
    (hχ : χ ∈ dyadicCutoffClass) (hρ : I.ρ ∈ mollifierClass)
    (ϰ : ℝ) (ω : Ω) {m j : ℕ} (hj : j + 3 ≤ m) :
    (I.D ϰ ω m).ansatz.linear j = (I.D ϰ ω (j + 3)).ansatz.linear j := by
  funext t x
  rw [cutoffLinear_eq_raw I hχ hρ, cutoffLinear_eq_raw I hχ hρ]
  simp only [cutoffLinearConn, cutoffLinearHiggs,
    cutoffLinearBlock_eq_unregulated _ _ hχ hρ hj,
    cutoffLinearBlock_eq_unregulated _ _ hχ hρ (le_refl (j + 3))]

/-- Internal. Summable moment bounds on the admissible modified block norms give the
cutoff supremum, each cutoff's a.e. measurability, and the a.s. two-cutoff limit. -/
theorem cutoffLinearModSolNorm_control_of_band_moments (I : Inputs S χ Ω)
    [IsProbabilityMeasure I.P] (hχ : χ ∈ dyadicCutoffClass) (hρ : I.ρ ∈ mollifierClass)
    {ϰ A : ℝ} (hκ : 0 < kappaOf ϰ) (hr : 1 ≤ rOf ϰ) (hA : 0 ≤ A)
    (b : ℕ → ℝ≥0∞) (hb : (∑' j, b j) < ⊤)
    (hMeas : ∀ j : ℕ, lowDyadicScale I.T ≤ (2 : ℝ) ^ j → ∀ m : ℕ,
      AEMeasurable (fun ω => modSolBlockNorm (yAct S) I.B ϰ I.T (-kappaOf ϰ)
        ((2 : ℝ) ^ j) ((I.D ϰ ω m).ansatz.linear j)) I.P)
    (hMoment : ∀ j : ℕ, lowDyadicScale I.T ≤ (2 : ℝ) ^ j →
      ∀ (m : ℕ) (p : ℝ), 2 ≤ p →
      eLpNorm (fun ω => modSolBlockNorm (yAct S) I.B ϰ I.T (-kappaOf ϰ)
        ((2 : ℝ) ^ j) ((I.D ϰ ω m).ansatz.linear j)) (ENNReal.ofReal p) I.P ≤
        ENNReal.ofReal (A * p ^ (1 / 2 : ℝ)) * b j) :
    Control I.P (fun ω m => (I.D ϰ ω m).ansatz.linear)
      (modSolNorm (yAct S) I.B ϰ I.T (-kappaOf ϰ)) 1 (5 * A * (∑' j, b j).toReal) := by
  classical
  let X (ω : Ω) (m : ℕ) := (I.D ϰ ω m).ansatz.linear
  let α := -kappaOf ϰ
  let N := modSolNorm (yAct S) I.B ϰ I.T α
  let B (j : ℕ) := modSolBlockNorm (yAct S) I.B ϰ I.T α ((2 : ℝ) ^ j)
  let U (j m : ℕ) (ω : Ω) :=
    if lowDyadicScale I.T ≤ (2 : ℝ) ^ j then B j (X ω m j) else 0
  let V (j : ℕ) (ω : Ω) := ⨆ m, U j m ω
  let Z (ω : Ω) := ∑' j, V j ω
  have hN (ω : Ω) (m : ℕ) : N (X ω m) = ⨆ j, U j m ω := by
    unfold N modSolNorm
    apply iSup_congr
    intro j
    by_cases h : lowDyadicScale I.T ≤ (2 : ℝ) ^ j
    · simp [U, B, h]
    · simp [U, h]
  have hu (j m : ℕ) : AEMeasurable (U j m) I.P := by
    by_cases h : lowDyadicScale I.T ≤ (2 : ℝ) ^ j
    · simpa only [U, ite_eq_left h] using hMeas j h m
    · simpa only [U, ite_eq_right h] using (aemeasurable_const (b := (0 : ℝ≥0∞)))
  have hCutMeas (m : ℕ) : AEMeasurable (fun ω => N (X ω m)) I.P := by
    simpa only [hN] using AEMeasurable.iSup (fun j => hu j m)
  have hSupMeas : AEMeasurable (fun ω => ⨆ m, N (X ω m)) I.P :=
    AEMeasurable.iSup hCutMeas
  have hv (j : ℕ) : AEMeasurable (V j) I.P := AEMeasurable.iSup (hu j)
  have hZ : AEMeasurable Z I.P := AEMeasurable.tsum hv
  have hV (p : ℝ) (hp : 2 ≤ p) (j : ℕ) :
      eLpNorm (V j) (ENNReal.ofReal p) I.P ≤
        5 * (ENNReal.ofReal (A * p ^ (1 / 2 : ℝ)) * b j) := by
    have hp₁ : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr (by linarith)
    refine (eLpNorm_iSup_le_of_dyadic_cutoff_plateau hp₁ j (U j) (hu j) ?_ ?_ ?_).2
    · intro m hj
      exact ae_of_all _ fun ω => by
        change U j m ω = 0
        dsimp only [U, X]
        rw [cutoffLinear_band_zero I hχ hρ ϰ ω hj]
        simp only [B, modSolBlockNorm_zero, ite_self]
    · intro m hj
      exact ae_of_all _ fun ω => by
        dsimp only [U, X]
        rw [cutoffLinear_band_plateau I hχ hρ ϰ ω hj]
    · intro m
      by_cases h : lowDyadicScale I.T ≤ (2 : ℝ) ^ j
      · simpa only [U, ite_eq_left h] using hMoment j h m p hp
      · have he : U j m = 0 := funext fun _ => ite_eq_right h
        rw [he, eLpNorm_zero]
        exact zero_le
  let M := 5 * A * (∑' j, b j).toReal
  have hZMom (p : ℝ) (hp : 2 ≤ p) :
      eLpNorm Z (ENNReal.ofReal p) I.P ≤ ENNReal.ofReal (M * p ^ (1 / 2 : ℝ)) := by
    let V' (j : ℕ) := (hv j).mk (V j)
    have he : Z =ᵐ[I.P] fun ω => ∑' j, V' j ω := by
      filter_upwards [ae_all_iff.2 fun j => (hv j).ae_eq_mk] with ω hω
      exact tsum_congr hω
    rw [eLpNorm_congr_ae he]
    have hV' (j : ℕ) : eLpNorm (V' j) (ENNReal.ofReal p) I.P ≤
        5 * (ENNReal.ofReal (A * p ^ (1 / 2 : ℝ)) * b j) := by
      rw [← eLpNorm_congr_ae (hv j).ae_eq_mk]
      exact hV p hp j
    have hsum := eLpNorm_tsum_weighted_iSup_ennreal_le (ι := fun _ => Unit)
      (D := fun j _ => V' j) (fun j _ => (hv j).measurable_mk) (by linarith : 1 ≤ p)
      (fun _ => 1) _ (fun _ => ENNReal.one_ne_top) (fun j _ => hV' j)
    simp only [iSup_unique, one_mul, Fintype.card_unit, Nat.cast_one, ENNReal.one_rpow] at hsum
    refine hsum.trans_eq ?_
    simp_rw [← mul_assoc, ENNReal.tsum_mul_left]
    rw [← ENNReal.ofReal_toReal hb.ne, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (5 : ℝ)),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp only [M]
    ring
  refine ⟨⟨hSupMeas, ?_⟩, hCutMeas, ?_⟩
  · intro p hp
    have hDom : ∀ ω, (⨆ m, N (X ω m)) ≤ Z ω := by
      intro ω
      refine iSup_le fun m => ?_
      rw [hN]
      exact iSup_le fun j => (le_iSup (fun k => U j k ω) m).trans (le_tsum (fun k => V k ω) j)
    refine (eLpNorm_mono_enorm_ae (g := Z) hSupMeas.aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa only [enorm_eq_self] using hDom ω)).trans ?_
    simpa only [Nat.cast_one] using hZMom p hp
  · have hInt : (∫⁻ ω, Z ω ∂I.P) ≠ ⊤ := by
      have hL1 : (∫⁻ ω, Z ω ∂I.P) ≤ eLpNorm Z (ENNReal.ofReal 2) I.P := by
        simpa only [eLpNorm_one_eq_lintegral_enorm hZ.aestronglyMeasurable, enorm_eq_self] using
          (eLpNorm_le_eLpNorm_of_exponent_le (μ := I.P) (f := Z) (by norm_num :
            1 ≤ ENNReal.ofReal 2))
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hL1.trans (hZMom 2 le_rfl))
    filter_upwards [ae_lt_top' hZ hInt] with ω hω
    have hz := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
    refine ENNReal.tendsto_atTop_zero.2 fun ε hε => ?_
    have hε' : 0 < ε / 2 := by
      refine bot_lt_iff_ne_bot.2 fun h => hε.ne' ?_
      change ε / 2 = 0 at h
      rw [← ENNReal.add_halves ε, h, zero_add]
    obtain ⟨J, hJ⟩ := ENNReal.tendsto_atTop_zero.1 hz (ε / 2) hε'
    refine ⟨(J + 3, J + 3), fun mm hmm => ?_⟩
    refine (modSolNorm_le_iff ϰ α _).2 fun j hj => ?_
    by_cases hj' : j < J
    · have hm : j + 3 ≤ mm.1 := (by omega : j + 3 ≤ J + 3).trans hmm.1
      have hn : j + 3 ≤ mm.2 := (by omega : j + 3 ≤ J + 3).trans hmm.2
      change B j (X ω mm.1 j - X ω mm.2 j) ≤ ε
      dsimp only [X]
      rw [cutoffLinear_band_plateau I hχ hρ ϰ ω hm,
        cutoffLinear_band_plateau I hχ hρ ϰ ω hn, sub_self]
      exact (modSolBlockNorm_zero ϰ α ((2 : ℝ) ^ j)).le.trans zero_le
    · have hVJ : V j ω ≤ ε / 2 := hJ j (le_of_not_gt hj')
      have hCtrl (m : ℕ) : B j (X ω m j) ≤ ε / 2 := by
        have hm : U j m ω ≤ V j ω := le_iSup (fun k => U j k ω) m
        rw [show U j m ω = B j (X ω m j) from ite_eq_left hj] at hm
        exact hm.trans hVJ
      have hNeg : B j (-X ω mm.2 j) = B j (X ω mm.2 j) := by
        simpa only [neg_one_smul, enorm_neg, enorm_one, one_mul] using
          (modSolBlockNorm_smul (act := yAct S) (B := I.B) (T := I.T) ϰ α ((2 : ℝ) ^ j)
            (-1) (X ω mm.2 j))
      change B j (X ω mm.1 j - X ω mm.2 j) ≤ ε
      rw [sub_eq_add_neg]
      calc
        _ ≤ B j (X ω mm.1 j) + B j (-X ω mm.2 j) :=
          modSolBlockNorm_add_le _ _ _ (neg_neg_of_pos hκ) hr
        _ ≤ ε / 2 + ε / 2 := add_le_add (hCtrl mm.1) (hNeg.trans_le (hCtrl mm.2))
        _ = ε := ENNReal.add_halves _


private theorem aeMeasurable_iSup_of_lowerSemicontinuous {ι : Type*} [TopologicalSpace ι]
    [SeparableSpace ι] {P : Measure Ω} {F : ι → Ω → ℝ≥0∞}
    (hF : ∀ i, AEMeasurable (F i) P) (hc : ∀ ω, LowerSemicontinuous (fun i => F i ω)) :
    AEMeasurable (fun ω => ⨆ i, F i ω) P := by
  obtain ⟨J, hJ, hDense⟩ := TopologicalSpace.exists_countable_dense ι
  let : Countable J := hJ.to_subtype
  have he (ω : Ω) : (⨆ i : J, F i ω) = ⨆ i, F i ω := by
    refine le_antisymm (iSup_le fun i => le_iSup (fun i => F i ω) i.1) (iSup_le fun i => ?_)
    apply le_of_not_gt
    intro hi
    have hmem := hc ω i _ hi
    obtain ⟨v, hv, hv'⟩ := eventually_iff_exists_mem.1 hmem
    obtain ⟨j, hj, hjv⟩ := hDense.inter_nhds_nonempty hv
    exact ((hv' j hjv).not_ge) (le_iSup (fun a : J => F a ω) ⟨j, hj⟩)
  exact (AEMeasurable.iSup fun i : J => hF i.1).congr (ae_of_all _ he)

private theorem lowerSemicontinuous_weighted_timeReg {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {N α T c : ℝ} (hN : 0 < N) (hα : α < 0)
    (r : ℝ≥0∞) (f : ℝ → Torus2 → E) :
    LowerSemicontinuous (fun a : Icc (-1 : ℝ) α =>
      ENNReal.ofReal (N ^ (-(a : ℝ) + c)) * timeRegLrENorm T (a / 2) r f) := by
  let A := Icc (-1 : ℝ) α
  let W (a : A) := ENNReal.ofReal (N ^ (-(a : ℝ) + c))
  have hW : Continuous W := ENNReal.continuous_ofReal.comp
    ((Real.continuous_const_rpow hN.ne').comp (continuous_subtype_val.neg.add continuous_const))
  have hw₀ (a : A) : W a ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hN _)).ne'
  have hw₁ (a : A) : W a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmul (g : A → ℝ≥0∞) (hg : Continuous g) (hg₁ : ∀ a, g a ≠ ⊤) :
      Continuous (fun a => W a * g a) :=
    hW.ennreal_mul hg (fun a => Or.inr (hg₁ a)) (fun a => Or.inr (hw₁ a))
  have hm (g : ℝ≥0∞) : Continuous (fun a => W a * g) :=
    hW.ennreal_mul continuous_const (fun a => Or.inl (hw₀ a))
      (fun a => Or.inr (hw₁ a))
  let P (t : ℝ) (x : Torus2) := ∫ s in (0 : ℝ)..t, f s x
  change LowerSemicontinuous (fun a : A => W a * timeRegLrENorm T (a / 2) r f)
  by_cases hguard : AEStronglyMeasurable (Function.uncurry f)
        ((volume.restrict (Ioc 0 T)).prod (volume : Measure Torus2)) ∧
      ∀ᵐ x ∂(volume : Measure Torus2), IntegrableOn (fun s => f s x) (Ioc 0 T)
  · have he (a : A) : timeRegLrENorm T ((a : ℝ) / 2) r f =
        timeHolderLrENorm T (1 + (a : ℝ) / 2) r P := by
      unfold timeRegLrENorm
      rw [ite_eq_left (by linarith [a.2.2]), ite_eq_left hguard]
    simp only [he, timeHolderLrENorm, mul_add, ENNReal.mul_iSup]
    apply LowerSemicontinuous.add
    · exact lowerSemicontinuous_biSup fun t _ => (hm (eLpNorm (P t) r volume)).lowerSemicontinuous
    · apply lowerSemicontinuous_biSup
      intro s _
      apply lowerSemicontinuous_biSup
      intro t ht
      let E₀ := eLpNorm (P t - P s) r volume
      let b (a : A) := ENNReal.ofReal ((t - s) ^ (1 + (a : ℝ) / 2))
      have hd : 0 < t - s := sub_pos.mpr ht.1
      have hb : Continuous b := ENNReal.continuous_ofReal.comp
        ((Real.continuous_const_rpow hd.ne').comp
          (continuous_const.add (continuous_subtype_val.div_const 2)))
      have hbi (a : A) : (b a)⁻¹ ≠ ⊤ :=
        ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hd _)).ne'
      have hC : Continuous (fun a : A => (W a * (b a)⁻¹) * E₀) :=
        (hmul _ (continuous_inv.comp hb) hbi).ennreal_mul continuous_const
          (fun a => Or.inl (mul_ne_zero (hw₀ a) (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)))
          (fun a => Or.inr (ENNReal.mul_ne_top (hw₁ a) (hbi a)))
      convert hC.lowerSemicontinuous using 1
      funext a
      change W a * (E₀ / b a) = (W a * (b a)⁻¹) * E₀
      simp only [div_eq_mul_inv]
      ac_rfl
  · have he (a : A) : timeRegLrENorm T ((a : ℝ) / 2) r f = ⊤ := by
      unfold timeRegLrENorm
      rw [ite_eq_left (by linarith [a.2.2]), ite_eq_right hguard]
    simp_rw [he]
    exact (hm ⊤).lowerSemicontinuous

private theorem list_sum_word_moment {P : Measure Ω} {p D : ℝ≥0∞} (hp : 1 ≤ p)
    {W : List (Option (Fin 2)) → Ω → ℝ≥0∞} (l : List (List (Option (Fin 2))))
    (hm : ∀ w ∈ l, AEMeasurable (W w) P)
    (hD : ∀ w ∈ l, eLpNorm (W w) p P ≤ D) :
    AEMeasurable (fun ω => (l.map fun w => W w ω).sum) P ∧
      eLpNorm (fun ω => (l.map fun w => W w ω).sum) p P ≤ (l.length : ℝ≥0∞) * D := by
  induction l with
  | nil => simp
  | cons w l ih =>
    obtain ⟨hle, hb⟩ := ih (fun v hv => hm v (List.mem_cons_of_mem _ hv))
      (fun v hv => hD v (List.mem_cons_of_mem _ hv))
    refine ⟨(hm w (by simp)).add hle, (eLpNorm_add_le hp).trans ?_⟩
    exact (add_le_add (hD w (by simp)) hb).trans_eq (by simp [Nat.cast_add, add_mul, add_comm])

private theorem weight_timeReg_moment {P : Measure Ω} {U : Ω → ℝ≥0∞}
    (hm : AEMeasurable U P) {a κ N A p : ℝ} (hκ : 0 < κ) (hN : 0 < N)
    (hp : 8 / κ ≤ p) (hA : 0 ≤ A) {v : ℝ≥0∞} (hv : v ≠ ⊤)
    (hU : eLpNorm U (ENNReal.ofReal p) P ≤
      12 * (ENNReal.ofReal (A * ((N ^ 2)⁻¹) ^ (1 - (1 + a / 2 + κ / 4))) * v) *
        (1 - ((2 : ℝ≥0∞)⁻¹) ^ ((1 + a / 2 + κ / 4) - (1 + a / 2) - p⁻¹))⁻¹) :
    let D := (1 - ((2 : ℝ≥0∞)⁻¹) ^ (κ / 8))⁻¹
    eLpNorm (fun ω => ENNReal.ofReal (N ^ (-a - κ)) * U ω) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (12 * v.toReal * D.toReal * A * N ^ (-κ / 2)) := by
  intro D
  have hp₀ : 0 < p := (div_pos (by norm_num) hκ).trans_le hp
  have hg : κ / 8 ≤ (1 + a / 2 + κ / 4) - (1 + a / 2) - p⁻¹ := by
    have h := (div_le_iff₀ hκ).1 hp
    have hinv : p⁻¹ ≤ κ / 8 := (inv_le_iff_one_le_mul₀ hp₀).2 (by nlinarith)
    linarith
  have hD : D ≠ ⊤ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt
    (ENNReal.rpow_lt_one (by norm_num) (by positivity))).ne'
  have hInv : (1 - ((2 : ℝ≥0∞)⁻¹) ^ ((1 + a / 2 + κ / 4) - (1 + a / 2) - p⁻¹))⁻¹ ≤ D :=
    ENNReal.inv_le_inv' (tsub_le_tsub_left
      (ENNReal.rpow_le_rpow_of_exponent_ge (by norm_num) hg) 1)
  rw [eLpNorm_const_mul_ennreal hm.aestronglyMeasurable]
  refine (mul_le_mul_right (hU.trans (mul_le_mul_right hInv _)) _).trans_eq ?_
  have h : ((N ^ 2)⁻¹) ^ (1 - (1 + a / 2 + κ / 4)) = N ^ (a + κ / 2) := by
    rw [show (N ^ 2)⁻¹ = N ^ (-2 : ℝ) by rw [Real.rpow_neg hN.le]; norm_num,
      ← Real.rpow_mul hN.le]
    congr 1
    ring
  rw [h]
  have ht : v = ENNReal.ofReal v.toReal := (ENNReal.ofReal_toReal hv).symm
  have hi : D = ENNReal.ofReal D.toReal := (ENNReal.ofReal_toReal hD).symm
  conv_lhs => rw [ht, hi]
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  calc
    _ = (12 * v.toReal * D.toReal * A) * (N ^ (-a - κ) * N ^ (a + κ / 2)) := by ring
    _ = _ := by rw [← Real.rpow_add hN, show (-a - κ) + (a + κ / 2) = -κ / 2 by ring]

/-- Internal. Each modified linear block is a.e. measurable and has summable dyadic moments. -/
theorem cutoffLinearModSolNorm_band_moments (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    UniformBound S χ (fun I ϰ C =>
      ∀ j m : ℕ,
        let N := (2 : ℝ) ^ j
        let U := fun ω => modSolBlockNorm (yAct S) I.B ϰ I.T (-kappaOf ϰ)
          N ((I.D ϰ ω m).ansatz.linear j)
        AEMeasurable U I.P ∧ ∀ p : ℝ, 2 ≤ p →
          eLpNorm U (ENNReal.ofReal p) I.P ≤
            ENNReal.ofReal (rawScale I.T ϰ C 1 * p ^ (1 / 2 : ℝ)) *
              ENNReal.ofReal (N ^ (-kappaOf ϰ / 2))) := by
  unfold UniformBound
  filter_upwards [cutoffLinearWord_spatial_moments S hχ, cutoffLinearWord_timeReg_moments S hχ]
    with C₀ hS hT
  have hSmall : ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), ϰ ∈ Ioo (0 : ℝ) (1 / 2) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num :
      (0 : ℝ) < 1 / 2))] with ϰ h₀ h₁
    exact ⟨h₀, h₁⟩
  filter_upwards [hS, hT, hSmall] with ϰ hS hT hϰ
  obtain ⟨T₁, hT₁, Cs, hCs, hSpace⟩ := hS
  obtain ⟨T₂, hT₂, Ct, hCt, hTime⟩ := hT
  let κ := kappaOf ϰ
  let α := -κ
  let r := ENNReal.ofReal (rOf ϰ)
  have hκ : 0 < κ := pow_pos hϰ.1 _
  have hϰ₁ : ϰ < 1 := hϰ.2.trans (by norm_num)
  have hκ₁ : κ < 1 := pow_lt_one₀ hϰ.1.le hϰ₁ (by decide)
  have hr : 1 ≤ rOf ϰ := one_le_rOf hϰ.1 hϰ₁.le
  have hr' : 1 ≤ r := ENNReal.one_le_ofReal.mpr hr
  let Q := max (8 / κ) (rOf ϰ)
  have hQ : 2 ≤ Q :=
    ((le_div_iff₀ hκ).2 (by linarith)).trans (le_max_left _ _)
  let v := (volume (univ : Set Torus2)) ^ (1 / r.toReal)
  let D := (1 - ((2 : ℝ≥0∞)⁻¹) ^ (κ / 8))⁻¹
  have hv : v ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
  let B := Cs + 12 * v.toReal * D.toReal * Ct
  have hB : 0 < B := by dsimp [B]; positivity
  let L : ℕ := ∑ i : Fin 11, (spaceTimeWords i).length
  let T₀ := min T₁ T₂
  refine ⟨T₀, ⟨lt_min hT₁.1 hT₂.1, (min_le_left _ _).trans hT₁.2⟩,
    3 * ((L : ℝ) + 1) * B * Real.sqrt (Q / 2), by positivity, ?_⟩
  intro Ω _ I hI j m N U
  let : IsProbabilityMeasure I.P := hI.1
  have hT₀' : I.T ≤ T₀ := hI.2.2.1.2
  have hI₁ : I.Admissible C₀ ϰ T₁ :=
    ⟨hI.1, hI.2.1, ⟨hI.2.2.1.1, hT₀'.trans (min_le_left _ _)⟩, hI.2.2.2⟩
  have hI₂ : I.Admissible C₀ ϰ T₂ :=
    ⟨hI.1, hI.2.1, ⟨hI.2.2.1.1, hT₀'.trans (min_le_right _ _)⟩, hI.2.2.2⟩
  have hN : 0 < N := by dsimp [N]; positivity
  have hT' : 0 < I.T := hI.2.2.1.1
  let X (ω : Ω) := (I.D ϰ ω m).ansatz.linear j
  let J (w : List (Option (Fin 2))) := fun ω =>
    ENNReal.ofReal (N ^ (α - (parabolicOrder w : ℝ))) *
      weightedWordSup (yAct S) I.B I.T 0 (X ω) w
  let F (a : ℝ) (w : List (Option (Fin 2))) := fun ω =>
    ENNReal.ofReal (N ^ (-a + α - (parabolicOrder w : ℝ))) *
      timeRegLrENorm I.T (a / 2) r (spaceTimeDerivativeWord (yAct S) I.B I.T (X ω) w)
  let M (p : ℝ) := ENNReal.ofReal (B * I.T ^ (-deltaLossOf ϰ) * Real.sqrt p * N ^ (-κ / 2))
  have hweight (a : ℝ) (d : ℕ) :
      ENNReal.ofReal (N ^ (-a + α - (d : ℝ))) =
        ENNReal.ofReal (N ^ (-(d : ℝ))) * ENNReal.ofReal (N ^ (-a - κ)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hN.le _), ← Real.rpow_add hN]
    congr 2
    dsimp only [α]
    ring
  have hcancel (d : ℕ) : N ^ (-(d : ℝ)) * N ^ d = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hN, neg_add_cancel, Real.rpow_zero]
  have hWsp (q : ℝ) (hq : Q ≤ q) (w : List (Option (Fin 2))) (hw : parabolicOrder w ≤ 10) :
      AEMeasurable (J w) I.P ∧ eLpNorm (J w) (ENNReal.ofReal q) I.P ≤ M q := by
    obtain ⟨hmeas, hmoment⟩ := hSpace I hI₁ m j w (hw.trans (by decide))
    dsimp only [J]
    have he := hweight 0 (parabolicOrder w)
    simp only [neg_zero, zero_add, zero_sub] at he
    simp only [he, mul_assoc]
    refine ⟨aemeasurable_const.mul hmeas, ?_⟩
    rw [eLpNorm_const_mul_ennreal hmeas.aestronglyMeasurable]
    refine (mul_le_mul_right (hmoment q ((le_max_left _ _).trans hq)) _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hN.le _)]
    apply ENNReal.ofReal_le_ofReal
    have he' : N ^ (-(parabolicOrder w : ℝ)) *
        (Cs * I.T ^ (-deltaLossOf ϰ) * N ^ parabolicOrder w * Real.sqrt q * N ^ (-κ / 2)) =
          Cs * I.T ^ (-deltaLossOf ϰ) * Real.sqrt q * N ^ (-κ / 2) := by
      calc
        _ = (N ^ (-(parabolicOrder w : ℝ)) * N ^ parabolicOrder w) *
            (Cs * I.T ^ (-deltaLossOf ϰ) * Real.sqrt q * N ^ (-κ / 2)) := by ring
        _ = _ := by rw [hcancel, one_mul]
    rw [he']
    have hCB : Cs ≤ B := le_add_of_nonneg_right (by positivity)
    gcongr
  have hWtm (q : ℝ) (hq : Q ≤ q) (a : ℝ) (ha : a ∈ Icc (-1 : ℝ) α)
      (w : List (Option (Fin 2))) (hw : parabolicOrder w ≤ 10) :
      AEMeasurable (F a w) I.P ∧ eLpNorm (F a w) (ENNReal.ofReal q) I.P ≤ M q := by
    have hqa : 8 / κ ≤ q := (le_max_left _ _).trans hq
    have hqpos : 0 < q := (by norm_num : (0 : ℝ) < 2).trans_le (hQ.trans hq)
    have hqi : q⁻¹ ≤ κ / 8 := (inv_le_iff_one_le_mul₀ hqpos).2 (by
      have h := (div_le_iff₀ hκ).1 hqa
      nlinarith)
    have ha' : a ≤ -κ := ha.2
    obtain ⟨hm, hmoment⟩ := hTime I hI₂ m j w (hw.trans (by decide)) (1 + a / 2)
      (1 + a / 2 + κ / 4) q r (by linarith [ha.1]) (by linarith)
      (by linarith [ha.1]) (by linarith) (by linarith) (hQ.trans hq) hr'
      (ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans hq))
    rw [show 1 + a / 2 - 1 = a / 2 by ring] at hm hmoment
    let Z := fun ω => timeRegLrENorm I.T (a / 2) r
      (spaceTimeDerivativeWord (yAct S) I.B I.T (X ω) w)
    have hz := weight_timeReg_moment (U := Z) hm hκ hN hqa
      (A := Ct * I.T ^ (-deltaLossOf ϰ) * N ^ parabolicOrder w * Real.sqrt q) (by positivity)
      hv hmoment
    dsimp only [F]
    simp only [hweight, mul_assoc]
    have hm' : AEMeasurable (fun ω => ENNReal.ofReal (N ^ (-a - κ)) * Z ω) I.P :=
      aemeasurable_const.mul hm
    refine ⟨aemeasurable_const.mul hm', ?_⟩
    rw [eLpNorm_const_mul_ennreal hm'.aestronglyMeasurable]
    refine (mul_le_mul_right hz _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hN.le _)]
    apply ENNReal.ofReal_le_ofReal
    have he : N ^ (-(parabolicOrder w : ℝ)) * (12 * v.toReal * D.toReal *
        (Ct * I.T ^ (-deltaLossOf ϰ) * N ^ parabolicOrder w * Real.sqrt q) * N ^ (-κ / 2)) =
        (12 * v.toReal * D.toReal * Ct) * I.T ^ (-deltaLossOf ϰ) * Real.sqrt q * N ^ (-κ / 2) := by
      calc
        _ = (N ^ (-(parabolicOrder w : ℝ)) * N ^ parabolicOrder w) *
            ((12 * v.toReal * D.toReal * Ct) * I.T ^ (-deltaLossOf ϰ) * Real.sqrt q *
              N ^ (-κ / 2)) := by ring
        _ = _ := by rw [hcancel, one_mul]
    rw [he]
    have hCB : 12 * v.toReal * D.toReal * Ct ≤ B := le_add_of_nonneg_left hCs.le
    gcongr
  have hOrd (i : Fin 11) (w : List (Option (Fin 2))) (hw : w ∈ spaceTimeWords i) :
      parabolicOrder w = i := (mem_spaceTimeWords_iff _ _).1 hw
  let WS (ω : Ω) := ⨆ i : Fin 11, ((spaceTimeWords i).map fun w => J w ω).sum
  let WT (a : ℝ) (ω : Ω) := ⨆ i : Fin 11, ((spaceTimeWords i).map fun w => F a w ω).sum
  have hSup (q : ℝ) (hq : Q ≤ q) (G : List (Option (Fin 2)) → Ω → ℝ≥0∞)
      (hG : ∀ w, parabolicOrder w ≤ 10 →
        AEMeasurable (G w) I.P ∧ eLpNorm (G w) (ENNReal.ofReal q) I.P ≤ M q) :
      AEMeasurable (fun ω => ⨆ i : Fin 11, ((spaceTimeWords i).map fun w => G w ω).sum) I.P ∧
      eLpNorm (fun ω => ⨆ i : Fin 11, ((spaceTimeWords i).map fun w => G w ω).sum)
        (ENNReal.ofReal q) I.P ≤ (L : ℝ≥0∞) * M q := by
    have hp := ENNReal.one_le_ofReal.mpr ((by norm_num : (1 : ℝ) ≤ 2).trans (hQ.trans hq))
    let Uᵢ (i : Fin 11) (ω : Ω) := ((spaceTimeWords i).map fun w => G w ω).sum
    have hh (i : Fin 11) := list_sum_word_moment hp (W := G) (D := M q) (spaceTimeWords i)
      (fun w hw => (hG w ((hOrd i w hw).trans_le (by omega))).1)
      (fun w hw => (hG w ((hOrd i w hw).trans_le (by omega))).2)
    have hm := AEMeasurable.iSup fun i : Fin 11 => (hh i).1
    refine ⟨hm, (eLpNorm_mono_enorm_ae (g := ∑ i : Fin 11, Uᵢ i) hm.aestronglyMeasurable
      (ae_of_all _ fun ω => by
        simp only [enorm_eq_self, Finset.sum_apply]
        exact iSup_le fun i => Finset.single_le_sum (f := fun i => Uᵢ i ω) (fun _ _ => zero_le)
          (Finset.mem_univ i))).trans ((eLpNorm_sum_le hp).trans ?_)⟩
    refine (Finset.sum_le_sum fun i _ => (hh i).2).trans_eq ?_
    rw [← Finset.sum_mul]
    exact congrArg (fun x : ℝ≥0∞ => x * M q) (Nat.cast_sum _ _).symm
  have hSet : ∀ᵐ ω ∂I.P, IsParabolicC10On (yAct S) I.B I.T (X ω) := by
    obtain ⟨_, _, hSm⟩ := ae_cutoffLinearRealizations I hχ hT₁.2 hκ hκ₁ hI₁
    exact hSm.mono fun _ hω => isParabolicC10On_of_contDiffOn (yAct S)
      hI.2.2.2.2.1.1.2.1.1 (hω m j).1
  have hSNorm : (fun ω => solBlockNorm (yAct S) I.B I.T α 0 N (X ω)) =ᵐ[I.P] WS := by
    filter_upwards [hSet] with ω hω
    simp only [solBlockNorm, hω, ite_true, weightedSpaceTimeSup, WS, ← List.sum_map_mul_left]
    refine iSup_congr fun i => ?_
    congr 1
    exact List.map_congr_left fun w hw => by simp only [J, hOrd i w hw]
  have hTNorm (a : ℝ) (ω : Ω) :
      (⨆ i : Fin 11, ENNReal.ofReal (N ^ (-a + α - (i : ℕ))) *
        ((spaceTimeWords i).map fun w => timeRegLrENorm I.T (a / 2) r
          (spaceTimeDerivativeWord (yAct S) I.B I.T (X ω) w)).sum) = WT a ω := by
    simp only [WT, ← List.sum_map_mul_left]
    refine iSup_congr fun i => ?_
    congr 1
    exact List.map_congr_left fun w hw => by simp only [F, hOrd i w hw]
  have hWTMeas : AEMeasurable (fun ω => ⨆ a : Icc (-1 : ℝ) α, WT a ω) I.P := by
    apply aeMeasurable_iSup_of_lowerSemicontinuous
    · exact fun a => (hSup Q le_rfl _ (hWtm Q le_rfl a a.2)).1
    · intro ω
      apply lowerSemicontinuous_iSup
      intro i
      have hList (l : List (List (Option (Fin 2)))) :
          LowerSemicontinuous (fun a : Icc (-1 : ℝ) α => (l.map fun w => F a w ω).sum) := by
        induction l with
        | nil => exact lowerSemicontinuous_const
        | cons w l ih =>
          have hW := lowerSemicontinuous_weighted_timeReg (T := I.T)
            (c := α - (parabolicOrder w : ℝ)) hN (neg_neg_of_pos hκ) r
            (spaceTimeDerivativeWord (yAct S) I.B I.T (X ω) w)
          simpa only [List.map_cons, List.sum_cons, F, sub_eq_add_neg, add_assoc] using hW.add ih
      exact hList _
  have hUeq : U =ᵐ[I.P] fun ω => WS ω + ⨆ a : Icc (-1 : ℝ) α, WT a ω := by
    filter_upwards [hSNorm] with ω hω
    unfold U modSolBlockNorm
    rw [hω]
    congr 1
    rw [iSup_subtype']
    exact iSup_congr fun a => hTNorm a ω
  have hUmeas := ((hSup Q le_rfl _ (hWsp Q le_rfl)).1.add hWTMeas).congr hUeq.symm
  refine ⟨hUmeas, fun p hp => ?_⟩
  let q := max p Q
  have hq : Q ≤ q := le_max_right _ _
  have hpq : p ≤ q := le_max_left _ _
  have hq₁ : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr (by linarith)
  have hEnds : U ≤ᵐ[I.P] (fun ω => WS ω + (WT (-1) ω + WT α ω)) := by
    filter_upwards [hSNorm] with ω hω
    exact (modSolBlockNorm_le_spatial_add_temporal_endpoints (yAct S) I.B ϰ I.T α N
      (neg_neg_of_pos hκ) hN (X ω)).trans_eq
      (by
        rw [hω]
        exact congrArg (WS ω + ·) (congrArg₂ (· + ·) (hTNorm (-1) ω) (hTNorm α ω)))
  have hLo : (-1 : ℝ) ∈ Icc (-1 : ℝ) α := ⟨le_rfl, by dsimp [α]; linarith⟩
  have hHi : α ∈ Icc (-1 : ℝ) α := ⟨hLo.2, le_rfl⟩
  have hBound : eLpNorm U (ENNReal.ofReal q) I.P ≤ 3 * ((L : ℝ≥0∞) * M q) := by
    refine (eLpNorm_mono_enorm_ae (g := WS + (WT (-1) + WT α)) hUmeas.aestronglyMeasurable
      (hEnds.mono fun _ h => by simpa only [Pi.add_apply, enorm_eq_self] using h)).trans
      ((eLpNorm_add_le hq₁).trans ?_)
    exact (add_le_add (hSup q hq _ (hWsp q hq)).2 ((eLpNorm_add_le hq₁).trans
      (add_le_add (hSup q hq _ (hWtm q hq _ hLo)).2 (hSup q hq _ (hWtm q hq _ hHi)).2))).trans_eq
      (by rw [show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num]; simp only [add_mul, one_mul]; ac_rfl)
  refine (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpq)).trans (hBound.trans ?_)
  have hT'' : I.T ≤ 1 := hI₁.2.2.1.2.trans (hT₁.2.trans (by norm_num))
  have hLoss : I.T ^ (-deltaLossOf ϰ) ≤ I.T ^ (-((1 : ℝ) * lambda1Of ϰ / 2)) := by
    apply Real.rpow_le_rpow_of_exponent_ge hT' hT''
    have hPow : ϰ ^ (254 : ℕ) ≤ 1 / 2 :=
      (pow_le_pow_left₀ hϰ.1.le hϰ.2.le _).trans (by norm_num)
    dsimp [deltaLossOf, lambda1Of]
    rw [show (256 : ℕ) = 2 + 254 by decide, pow_add]
    nlinarith only [mul_le_mul_of_nonneg_left hPow (sq_nonneg ϰ)]
  have hSqrt : Real.sqrt q ≤ Real.sqrt (Q / 2) * Real.sqrt p := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ Q / 2)]
    apply Real.sqrt_le_sqrt
    exact max_le (by nlinarith) (by nlinarith)
  dsimp only [M, rawScale, Nat.cast_one]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.sqrt_eq_rpow]
  calc
    _ ≤ 3 * ((L : ℝ) * (B * I.T ^ (-((1 : ℝ) * lambda1Of ϰ / 2)) *
        (Real.sqrt (Q / 2) * Real.sqrt p) * N ^ (-κ / 2))) := by gcongr
    _ ≤ _ := by
      let c := 3 * B * Real.sqrt (Q / 2) * I.T ^ (-((1 : ℝ) * lambda1Of ϰ / 2)) *
        Real.sqrt p * N ^ (-κ / 2)
      have hc : 0 ≤ c := by dsimp [c]; positivity
      calc
        _ = c * (L : ℝ) := by dsimp [c]; ring
        _ ≤ c * ((L : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith) hc
        _ = _ := by dsimp [c, κ]; ring_nf

theorem cutoffLinearModSolNorm_control (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (_hχ : χ ∈ dyadicCutoffClass) :
    UniformBound S χ (fun I ϰ C =>
      Control I.P (fun ω m => (I.D ϰ ω m).ansatz.linear)
        (modSolNorm (yAct S) I.B ϰ I.T (-kappaOf ϰ)) 1 (rawScale I.T ϰ C 1)) := by
  unfold UniformBound
  filter_upwards [cutoffLinearModSolNorm_band_moments S _hχ] with C₀ hBand
  have hsmall : ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), ϰ ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
      with ϰ h₀ h₁
    exact ⟨h₀, h₁⟩
  filter_upwards [hBand, hsmall] with ϰ hBand hϰ
  obtain ⟨T₀, hT₀, C, hC, hBand⟩ := hBand
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  let b (j : ℕ) := ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-kappaOf ϰ / 2))
  have hb : (∑' j, b j) < ⊤ := by
    have he (j : ℕ) : b j = ENNReal.ofReal ((2 : ℝ) ^ (-kappaOf ϰ / 2)) ^ j := by
      dsimp only [b]
      rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
    simp_rw [he]
    exact tsum_geometric_lt_top.mpr (ENNReal.ofReal_lt_one.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))
  have hb₀ : 0 < (∑' j, b j).toReal :=
    ENNReal.toReal_pos ((ENNReal.ofReal_pos.mpr (by positivity : 0 < ((2 : ℝ) ^ (0 : ℕ)) ^
      (-kappaOf ϰ / 2))).trans_le (le_tsum b 0)).ne' hb.ne
  refine ⟨T₀, hT₀, 5 * C * (∑' j, b j).toReal, by positivity, ?_⟩
  intro Ω _ I hI
  let : IsProbabilityMeasure I.P := hI.1
  have hR : 0 ≤ rawScale I.T ϰ C 1 := by
    have hT : 0 < I.T := hI.2.2.1.1
    unfold rawScale
    positivity
  convert cutoffLinearModSolNorm_control_of_band_moments I _hχ hI.2.2.2.1 hκ
    (one_le_rOf hϰ.1 hϰ.2.le) hR b hb
      (fun j _ m => (hBand I hI j m).1) (fun j _ m p hp => (hBand I hI j m).2 p hp) using 1
  unfold rawScale
  ring

end YangMillsGlobal.Proofs.CutoffEnhancement

end
