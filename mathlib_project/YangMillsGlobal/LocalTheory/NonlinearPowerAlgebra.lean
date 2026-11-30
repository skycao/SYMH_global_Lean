/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.CanonicalTensor
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import YangMillsGlobal.Frozen.Local.LowDyadicScale
public import YangMillsGlobal.Frozen.Local.SolNorm
public import YangMillsGlobal.Frozen.Local.TimeRegLrENorm
public import YangMillsGlobal.Frozen.Section8.NoiseCovarianceTensor

import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Frozen.Section7.SolutionSpacesHolder
import YangMillsGlobal.LocalTheory.SchauderAndParaproduct
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.LocalTheory.WeightedSpaces

/-!
# Algebra and reconstruction for the cubic nonlinear terms

Internal helpers for `Yang-Mills_Global.tex` §8.5 (L9904–9929). This module
expands the Wick cube, estimates the cubic difference after subtracting the
deterministic part, and bounds the weighted reconstruction in time Hölder norm.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology TensorProduct

namespace YangMillsGlobal.Proofs

variable {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

/-- Internal (job P7a; the decomposition `local:eq-power-type-p2`–`-p7` L9968–9987 in tensor
form, for one linear `T3 : (Y ⊗ Y) ⊗ Y → Y`). With the Wick cube
`wick3 u = u⊗u⊗u − σ Σ_a (e_a⊗e_a⊗u + e_a⊗u⊗e_a + u⊗e_a⊗e_a)` (the `powerThree` of
`makeEnhancedData`, `e` the standard orthonormal basis of `Y`) and `P₂ = g⊗g − σ Cov` (its
`powerTwo`), for all `σ, g, w, s`:
`T3(wick3(g + w)) − T3(s⊗s⊗s) = T3(wick3 g) + sym(P₂ ⊗ w) + [g w w] + (T3(w⊗w⊗w) − T3(s⊗s⊗s))`,
where `sym z = T3 z + T3(τ₁ z) + T3(τ₂ z)` with `τ₁ : a⊗b⊗c ↦ a⊗c⊗b`, `τ₂ : a⊗b⊗c ↦ c⊗a⊗b`, and
`[g w w]` collects the three terms with one `g`. This is the pointwise identity behind p2 (first
summand), p3–p5 (second), p6 (third) and p7 (fourth); the counterterm of `W` is the `σ`-part of
`sym(P₂ ⊗ w)` (the source distributes it as `+Cov(W)` in p4, `−2Cov(W)` in p5). Route:
`InnerProductSpace.canonicalCovariantTensor_eq_sum`, `TensorProduct.tmul_add`/`add_tmul`,
`map_add`, `module`. -/
theorem wickCubic_expand (σ : ℝ) (T3 : (Y ⊗[ℝ] Y) ⊗[ℝ] Y →ₗ[ℝ] Y) (g w s : Y) :
    let e := stdOrthonormalBasis ℝ Y
    let wick3 : Y → (Y ⊗[ℝ] Y) ⊗[ℝ] Y := fun u =>
      (u ⊗ₜ[ℝ] u) ⊗ₜ[ℝ] u -
        σ • ∑ a, ((e a ⊗ₜ[ℝ] e a) ⊗ₜ[ℝ] u + (e a ⊗ₜ[ℝ] u) ⊗ₜ[ℝ] e a +
          (u ⊗ₜ[ℝ] e a) ⊗ₜ[ℝ] e a)
    let sym : (Y ⊗[ℝ] Y) ⊗[ℝ] Y → Y := fun z =>
      T3 z + T3 (TensorProduct.rightComm ℝ Y Y Y z) +
        T3 ((TensorProduct.assoc ℝ Y Y Y).symm (TensorProduct.comm ℝ (Y ⊗[ℝ] Y) Y z))
    T3 (wick3 (g + w)) - T3 ((s ⊗ₜ[ℝ] s) ⊗ₜ[ℝ] s) =
      T3 (wick3 g) + sym ((g ⊗ₜ[ℝ] g - σ • noiseCovarianceTensor 𝔤 V) ⊗ₜ[ℝ] w) +
        (T3 ((g ⊗ₜ[ℝ] w) ⊗ₜ[ℝ] w) + T3 ((w ⊗ₜ[ℝ] g) ⊗ₜ[ℝ] w) +
          T3 ((w ⊗ₜ[ℝ] w) ⊗ₜ[ℝ] g)) +
        (T3 ((w ⊗ₜ[ℝ] w) ⊗ₜ[ℝ] w) - T3 ((s ⊗ₜ[ℝ] s) ⊗ₜ[ℝ] s)) := by
  simp only [noiseCovarianceTensor,
    InnerProductSpace.canonicalCovariantTensor_eq_sum Y (stdOrthonormalBasis ℝ Y),
    TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sub_tmul,
    ← TensorProduct.smul_tmul', TensorProduct.sum_tmul, map_add, map_sub, map_smul,
    map_sum, TensorProduct.rightComm_tmul, TensorProduct.comm_tmul,
    TensorProduct.assoc_symm_tmul, Finset.sum_add_distrib, smul_add]
  abel


/-- Internal (job P7a; L10038–10046, `local:eq-power-type-p7`, tensor form of
`exists_norm_cubic_sub_cubic_le`): with `w = s + (w − s)` the cubic in `s` cancels, so
`‖T3(w⊗w⊗w) − T3(s⊗s⊗s)‖ ≤ C ‖w − s‖ (‖s‖ + ‖w − s‖)²`. Route: expand, `T3` is continuous
(finite dimension), `‖(a⊗b)⊗c‖ = ‖a‖‖b‖‖c‖`. -/
theorem exists_norm_tensorCubic_sub_le (T3 : (Y ⊗[ℝ] Y) ⊗[ℝ] Y →ₗ[ℝ] Y) :
    ∃ C : ℝ, 0 < C ∧ ∀ w s : Y,
      ‖T3 ((w ⊗ₜ[ℝ] w) ⊗ₜ[ℝ] w) - T3 ((s ⊗ₜ[ℝ] s) ⊗ₜ[ℝ] s)‖ ≤
        C * ‖w - s‖ * (‖s‖ + ‖w - s‖) ^ 2 := by
  let tensorNormedSpace : NormedSpace ℝ ((Y ⊗[ℝ] Y) ⊗[ℝ] Y) :=
    (TensorProduct.instInnerProductSpace (𝕜 := ℝ)).toNormedSpace
  let L : ((Y ⊗[ℝ] Y) ⊗[ℝ] Y) →L[ℝ] Y := T3.toContinuousLinearMap
  refine ⟨3 * (‖L‖ + 1), by positivity, ?_⟩
  intro w s
  let d := w - s
  let M := ‖s‖ + ‖d‖
  let F (a b c : Y) := T3 ((a ⊗ₜ[ℝ] b) ⊗ₜ[ℝ] c)
  have hw : ‖w‖ ≤ M := by
    have hwd : s + d = w := by simp [d]
    simpa only [hwd] using norm_add_le s d
  have hs : ‖s‖ ≤ M := le_add_of_nonneg_right (norm_nonneg d)
  have hF (a b c : Y) : ‖F a b c‖ ≤ ‖L‖ * (‖a‖ * ‖b‖ * ‖c‖) := by
    simpa only [F, L, LinearMap.coe_toContinuousLinearMap', TensorProduct.norm_tmul] using
      L.le_opNorm ((a ⊗ₜ[ℝ] b) ⊗ₜ[ℝ] c)
  have hsplit : F w w w - F s s s = F d w w + F s d w + F s s d := by
    simp only [F, d, TensorProduct.sub_tmul, TensorProduct.tmul_sub, map_sub]
    abel
  change ‖F w w w - F s s s‖ ≤ 3 * (‖L‖ + 1) * ‖d‖ * M ^ 2
  rw [hsplit]
  calc
    _ ≤ ‖F d w w‖ + ‖F s d w‖ + ‖F s s d‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖L‖ * (‖d‖ * M * M) + ‖L‖ * (M * ‖d‖ * M) + ‖L‖ * (M * M * ‖d‖) := by
      refine add_le_add (add_le_add ((hF _ _ _).trans ?_) ((hF _ _ _).trans ?_))
        ((hF _ _ _).trans ?_) <;> gcongr
    _ = 3 * ‖L‖ * ‖d‖ * M ^ 2 := by ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right zero_le_one

private theorem eLpNorm_top_tsum_le_of_summable {ι E : Type*} [Countable ι]
    [NormedAddCommGroup E] (f : ι → Torus2 → E)
    (hf : ∀ x, Summable fun i => f i x) (hfin : (∑' i, eLpNorm (f i) ⊤ volume) ≠ ⊤) :
    eLpNorm (fun x => ∑' i, f i x) ⊤ volume ≤ ∑' i, eLpNorm (f i) ⊤ volume := by
  have hmeas (i : ι) : AEStronglyMeasurable (f i) volume :=
    aestronglyMeasurable_of_eLpNorm_ne_top ((le_tsum _ i).trans_lt hfin.lt_top).ne
  have hsum : AEStronglyMeasurable (fun x => ∑' i, f i x) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun s : Finset ι => s.aestronglyMeasurable_fun_sum fun i _ => hmeas i)
      (Eventually.of_forall fun x => (hf x).hasSum)
  rw [eLpNorm_exponent_top hsum]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  have hbound : ∀ᵐ x ∂(volume : Measure Torus2), ∀ i, ‖f i x‖ₑ ≤ eLpNorm (f i) ⊤ volume :=
    ae_all_iff.2 fun i => (ae_le_eLpNormEssSup (f := f i)).mono fun _ hx =>
      hx.trans eLpNormEssSup_le_eLpNorm_top
  filter_upwards [hbound] with x hx
  exact enorm_tsum_le_tsum_enorm.trans (tsum_le_tsum hx)


/-- Internal (job P7a helper; `local:lem-solution-spaces-hoelder` L8298–8314 summed over the
blocks, the step `‖t^{3λ/2} W‖_{C_t^{2κ}L^∞} ≲ ‖W⋆‖_{S^{5κ,−3λ}}` of L10024 and its analogues at
L10031–10034). For `0 < β < α`, the weighted reconstruction of a supported sequence is
`C_t^{β/2} L^∞`-Hölder: `‖t^{−η/2} Σ'_N W_N‖_{C_t^{β/2}L^∞} ≤ C ‖W⋆‖_{S^{α,η}}`. Route:
`solution_spaces_hoelder` at `m = 0` per block (`M^{−α+β}`), the dyadic tail sum
(`sum_dyadic_tail_rpow_neg_le`, `N_lo ≥ 1`), and subadditivity of `timeHolderLrENorm` (at `r = ⊤`)
over an absolutely convergent pointwise series (`summable_norm_reconstruction_of_solNorm_ne_top`
pattern; every block vanishes at `t = 0` by the support condition). -/
theorem timeRegLrENorm_weighted_tsum_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {α η β c : ℝ} (hη : -2 < η) (hη' : η ≤ 0) (hβ : 0 < β)
    (hβ' : β ≤ 2) (hαβ : β < α) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤) (T : ℝ)
      (W : ℕ → ℝ → Torus2 → E), 0 < T → T ≤ 1 / 128 →
      (∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Icc (0 : ℝ) T,
        t < c / ((2 : ℝ) ^ j) ^ 2 → W j t = 0) →
      timeRegLrENorm T (β / 2) ⊤ (fun t x => t ^ (-η / 2) •
          ∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}, W j t x) ≤
        ENNReal.ofReal C * solNorm act B T α η W := by
  classical
  obtain ⟨A, hA⟩ := Section7Draft.solution_spaces_hoelder (𝔤 := 𝔤) (E := E) (α := α)
    (m := 0) hη hη' hβ.le hβ' (Nat.zero_le _) hc
  obtain ⟨D, hD, htail⟩ := sum_dyadic_tail_rpow_neg_le (sub_pos.mpr hαβ)
  let K := max A 1
  have hK : 0 < K := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨K * D, mul_pos hK hD, ?_⟩
  intro act B T W hT hT' hsupport
  let N := solNorm act B T α η W
  change _ ≤ ENNReal.ofReal (K * D) * N
  by_cases hN : N = ⊤
  · rw [hN, ENNReal.mul_top ((ENNReal.ofReal_pos.mpr (by positivity)).ne')]
    exact le_top
  have hNfin : N < ⊤ := lt_top_iff_ne_top.mpr hN
  let J : Set ℕ := {j | lowDyadicScale T ≤ (2 : ℝ) ^ j}
  let weight (j : ℕ) := ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-(α - β)))
  have hweights : (∑' j : J, weight j) ≤ ENNReal.ofReal D := by
    rw [tsum_subtype J weight]
    refine ENNReal.tsum_le_of_sum_range_le fun L => ?_
    simp only [Set.indicator_apply, J, Set.mem_ofPred_eq, ← Finset.sum_filter, weight]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => Real.rpow_nonneg (by positivity) _)]
    obtain ⟨k, hk⟩ := exists_lowDyadicScale_eq_two_pow hT hT'
    have hlow : 1 ≤ lowDyadicScale T := hk ▸ one_le_pow₀ (by norm_num)
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ D * lowDyadicScale T ^ (-(α - β)) :=
        htail _ (zero_lt_one.trans_le hlow) L
      _ ≤ D := mul_le_of_le_one_right hD.le
        (Real.rpow_le_one_of_one_le_of_nonpos hlow (by linarith))
  let q (j : J) (t : ℝ) (x : Torus2) := t ^ (-η / 2) • W j t x
  let p (j : J) := timeHolderLrENorm T (β / 2) ⊤ (q j)
  have hreg (f : ℝ → Torus2 → E) :
      timeRegLrENorm T (β / 2) ⊤ f = timeHolderLrENorm T (β / 2) ⊤ f := by
    have hpos : 0 < β / 2 := by positivity
    simp only [timeRegLrENorm, not_lt.mpr hpos.le, hpos.ne', ite_false]
  have hp (j : J) : p j ≤ ENNReal.ofReal K * weight j * N := by
    have hblock := hA act B T j (W j) hT hT' j.property (hsupport j j.property)
    have hnorm : solBlockNorm act B T α η ((2 : ℝ) ^ (j : ℕ)) (W j) ≤ N :=
      (solNorm_le_iff α η W).mp le_rfl j j.property
    calc
      p j ≤ ENNReal.ofReal A * weight j *
          solBlockNorm act B T α η ((2 : ℝ) ^ (j : ℕ)) (W j) := by
        simpa only [spaceTimeWords, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, spaceTimeDerivativeWord, Nat.cast_zero, hreg,
          show -α + β = -(α - β) by ring, p, q, weight] using hblock
      _ ≤ _ := by gcongr; exact le_max_left _ _
  have hpSum : (∑' j : J, p j) ≤ ENNReal.ofReal (K * D) * N := by
    calc
      _ ≤ ∑' j : J, ENNReal.ofReal K * weight j * N := tsum_le_tsum hp
      _ = ENNReal.ofReal K * (∑' j : J, weight j) * N := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
      _ ≤ _ := by rw [ENNReal.ofReal_mul hK.le]; gcongr
  have hpFin : (∑' j : J, p j) < ⊤ :=
    hpSum.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hNfin)
  -- The empty word controls each point, including exceptional spatial points.
  have hq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : Torus2) :
      Summable fun j : J => q j t x := by
    apply Summable.of_enorm
    have hpoint (j : J) : ‖q j t x‖ₑ ≤ weight j * N := by
      rcases ht.1.eq_or_lt with ht0 | ht0
      -- Support gives vanishing at zero even when the time weight is one.
      · have hw0 := hsupport j j.property t ht
          (by rw [← ht0]; positivity)
        simp [q, hw0]
      have hbase : 0 < (2 : ℝ) ^ (j : ℕ) := by positivity
      have hpow := Real.rpow_pos_of_pos hbase α
      have hmem : ([] : List (Option (Fin 2))) ∈ spaceTimeWords (0 : Fin 11) := by
        simp [spaceTimeWords]
      have hsup : ‖q j t x‖ₑ ≤ weightedWordSup act B T η (W j) [] := by
        unfold weightedWordSup
        refine le_iSup_of_le t (le_iSup_of_le ⟨ht0, ht.2⟩ (le_iSup_of_le x ?_))
        simpa only [q, enorm_smul, Real.enorm_eq_ofReal (Real.rpow_nonneg ht0.le _),
          spaceTimeDerivativeWord] using (le_rfl : ‖q j t x‖ₑ ≤ ‖q j t x‖ₑ)
      have hscaled : ENNReal.ofReal (((2 : ℝ) ^ (j : ℕ)) ^ α) * ‖q j t x‖ₑ ≤ N := by
        refine (mul_le_mul_right hsup _).trans ?_
        refine le_trans ?_ ((solNorm_le_iff α η W).mp le_rfl j j.property)
        simpa only [Fin.val_zero, Nat.cast_zero, sub_zero] using
          weightedWordSup_le_solBlockNorm (act := act) (B := B) (T := T)
            α η ((2 : ℝ) ^ (j : ℕ)) (W j) 0 hmem
      calc
        ‖q j t x‖ₑ ≤ N / ENNReal.ofReal (((2 : ℝ) ^ (j : ℕ)) ^ α) :=
          (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hpow).ne')
            (Or.inl ENNReal.ofReal_ne_top)).mpr (by simpa only [mul_comm] using hscaled)
        _ = ENNReal.ofReal (((2 : ℝ) ^ (j : ℕ)) ^ (-α)) * N := by
          rw [ENNReal.div_eq_inv_mul, Real.rpow_neg hbase.le, ENNReal.ofReal_inv_of_pos hpow]
        _ ≤ weight j * N := by
          apply mul_le_mul_left
          apply ENNReal.ofReal_le_ofReal
          exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith)
    exact ((tsum_le_tsum hpoint).trans_lt (by
      rw [ENNReal.tsum_mul_right]
      exact ENNReal.mul_lt_top (hweights.trans_lt ENNReal.ofReal_lt_top) hNfin)).ne
  rw [hreg]
  change timeHolderLrENorm T (β / 2) ⊤
    (fun t x => t ^ (-η / 2) • ∑' j : J, W j t x) ≤ _
  have heq : (fun t x => t ^ (-η / 2) • ∑' j : J, W j t x) =
      fun t x => ∑' j : J, q j t x := by
    funext t x
    exact (tsum_const_smul'' _).symm
  rw [heq]
  let size (j : J) := ⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (q j t) ⊤ volume
  let seminorm (j : J) := ⨆ s ∈ Icc (0 : ℝ) T, ⨆ t ∈ Ioc s T,
    eLpNorm (q j t - q j s) ⊤ volume / ENNReal.ofReal ((t - s) ^ (β / 2))
  have hsize (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (j : J) :
      eLpNorm (q j t) ⊤ volume ≤ size j := le_iSup_of_le t (le_iSup_of_le ht le_rfl)
  have hseminorm (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Ioc s T) (j : J) :
      eLpNorm (q j t - q j s) ⊤ volume / ENNReal.ofReal ((t - s) ^ (β / 2)) ≤ seminorm j :=
    le_iSup_of_le s (le_iSup_of_le hs (le_iSup_of_le t (le_iSup_of_le ht le_rfl)))
  have hsizeFin : (∑' j, size j) < ⊤ :=
    (tsum_le_tsum fun j => self_le_add_right (size j) (seminorm j)).trans_lt hpFin
  have hseminormFin : (∑' j, seminorm j) < ⊤ :=
    (tsum_le_tsum fun j => self_le_add_left (seminorm j) (size j)).trans_lt hpFin
  have hsup : (⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (fun x => ∑' j : J, q j t x) ⊤ volume) ≤
      ∑' j, size j := by
    refine iSup₂_le fun t ht => ?_
    have hslice := tsum_le_tsum (hsize t ht)
    exact (eLpNorm_top_tsum_le_of_summable (fun j => q j t) (hq t ht)
      (hslice.trans_lt hsizeFin).ne).trans hslice
  have hquot : (⨆ s ∈ Icc (0 : ℝ) T, ⨆ t ∈ Ioc s T,
      eLpNorm ((fun x => ∑' j : J, q j t x) - (fun x => ∑' j : J, q j s x)) ⊤ volume /
        ENNReal.ofReal ((t - s) ^ (β / 2))) ≤ ∑' j, seminorm j := by
    refine iSup₂_le fun s hs => iSup₂_le fun t ht => ?_
    have ht' : t ∈ Icc (0 : ℝ) T := ⟨hs.1.trans ht.1.le, ht.2⟩
    let u := ENNReal.ofReal ((t - s) ^ (β / 2))
    have hu : u ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (sub_pos.mpr ht.1) _)).ne'
    have hdiv (a b : ℝ≥0∞) : a / u ≤ b ↔ a ≤ b * u :=
      ENNReal.div_le_iff_le_mul (Or.inl hu) (Or.inl ENNReal.ofReal_ne_top)
    have hdiff (j : J) : eLpNorm (q j t - q j s) ⊤ volume ≤ seminorm j * u :=
      (hdiv _ _).mp (hseminorm s t hs ht j)
    have hdiffSum : (∑' j, eLpNorm (q j t - q j s) ⊤ volume) ≤ (∑' j, seminorm j) * u := by
      rw [← ENNReal.tsum_mul_right]
      exact tsum_le_tsum hdiff
    have hdiffFin := hdiffSum.trans_lt (ENNReal.mul_lt_top hseminormFin ENNReal.ofReal_lt_top)
    have hsub : ((fun x => ∑' j : J, q j t x) - (fun x => ∑' j : J, q j s x)) =
        fun x => ∑' j : J, (q j t - q j s) x := by
      funext x
      exact ((hq t ht' x).tsum_sub (hq s hs x)).symm
    rw [hsub]
    apply (hdiv _ _).mpr
    exact (eLpNorm_top_tsum_le_of_summable _ (fun x => (hq t ht' x).sub (hq s hs x))
      hdiffFin.ne).trans hdiffSum
  calc
    _ ≤ (∑' j, size j) + (∑' j, seminorm j) := add_le_add hsup hquot
    _ = ∑' j : J, p j := tsum_add.symm
    _ ≤ _ := hpSum

end YangMillsGlobal.Proofs

end
