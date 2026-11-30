/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.ENat.Basic
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Probability.Process.Filtration
import Mathlib.Order.SuccPred.ENat
import YangMillsGlobal.Prelim.ZLemma.HFunction
import YangMillsGlobal.Probability.CondLExp
import YangMillsGlobal.Probability.CondLExpIter
import YangMillsGlobal.Probability.CondLExpJensen
import YangMillsGlobal.Probability.CondLExpRpow

/-! # Conditional optional stopping for `condLExp`

The bound uses the one-step conditional expectation inequality before stopping.
The stopped value is extended by zero on paths where the stopping time is infinite.
-/

public section

namespace YangMillsGlobal

open MeasureTheory
open scoped ENNReal

private theorem stoppedProcess_succ_apply {Ω : Type*} (S : ℕ → Ω → ℝ≥0∞)
    (σ : Ω → ℕ∞) (n : ℕ) (ω : Ω) :
    S (min (σ ω) (↑(n + 1) : ℕ∞)).toNat ω =
      if σ ω ≤ n then S (min (σ ω) (n : ℕ∞)).toNat ω else S (n + 1) ω := by
  split_ifs with h
  · rw [min_eq_left (h.trans (ENat.natCast_le_natCast.mpr (Nat.le_succ n))), min_eq_left h]
  · have hsucc : (↑(n + 1) : ℕ∞) ≤ σ ω := by
      rw [← ENat.succ_natCast]
      exact Order.succ_le_of_lt (lt_of_not_ge h)
    rw [min_eq_right hsucc, ENat.toNat_natCast]

private theorem measurable_stoppedProcess {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (𝒢 : Filtration ℕ m₀) (j : ℕ) (S : ℕ → Ω → ℝ≥0∞)
    (hS : ∀ n, Measurable[𝒢 (j + n)] (S n))
    (σ : Ω → ℕ∞) (hσ : ∀ n : ℕ, MeasurableSet[𝒢 (j + n)] {ω | σ ω ≤ n}) :
    ∀ n : ℕ, Measurable[𝒢 (j + n)] (fun ω => S (min (σ ω) (n : ℕ∞)).toNat ω) := by
  intro n
  induction n with
  | zero =>
    simpa only [ENat.natCast_zero, min_eq_right (zero_le (α := ℕ∞)), ENat.toNat_zero] using hS 0
  | succ n ih =>
    have hle : 𝒢 (j + n) ≤ 𝒢 (j + (n + 1)) :=
      𝒢.mono (Nat.add_le_add_left (Nat.le_succ n) j)
    simpa only [stoppedProcess_succ_apply S σ n] using
      Measurable.ite (hle _ (hσ n)) (ih.mono hle le_rfl) (hS (n + 1))

private theorem condLExp_stoppedProcess_succ_le {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] (𝒢 : Filtration ℕ m₀) (j : ℕ)
    (S : ℕ → Ω → ℝ≥0∞) (hS : ∀ n, Measurable[𝒢 (j + n)] (S n))
    (σ : Ω → ℕ∞) (hσ : ∀ n : ℕ, MeasurableSet[𝒢 (j + n)] {ω | σ ω ≤ n})
    (hstep : ∀ n : ℕ, ∀ᵐ ω ∂P, (n : ℕ∞) < σ ω →
      condLExp (𝒢 (j + n)) P (S (n + 1)) ω ≤ S n ω) (n : ℕ) :
    condLExp (𝒢 (j + n)) P (fun ω => S (min (σ ω) (↑(n + 1) : ℕ∞)).toNat ω) ≤ᵐ[P]
      (fun ω => S (min (σ ω) (n : ℕ∞)).toNat ω) := by
  let T : ℕ → Ω → ℝ≥0∞ := fun k ω => S (min (σ ω) (k : ℕ∞)).toNat ω
  let s : Set Ω := {ω | σ ω ≤ n}
  let mask : Ω → ℝ≥0∞ := sᶜ.indicator (fun _ => 1)
  have hs : MeasurableSet[𝒢 (j + n)] s := hσ n
  have hprev : Measurable[𝒢 (j + n)] (s.indicator (T n)) :=
    (measurable_stoppedProcess 𝒢 j S hS σ hσ n).indicator hs
  have hmask : Measurable[𝒢 (j + n)] mask := measurable_const.indicator hs.compl
  have hsplit : T (n + 1) = s.indicator (T n) + (fun ω => mask ω * S (n + 1) ω) := by
    funext ω
    change S (min (σ ω) (↑(n + 1) : ℕ∞)).toNat ω = _
    rw [stoppedProcess_succ_apply S σ n ω]
    by_cases hω : σ ω ≤ n <;> simp [T, mask, s, hω]
  change condLExp (𝒢 (j + n)) P (T (n + 1)) ≤ᵐ[P] T n
  rw [hsplit]
  have hadd := condLExp_add_left (mΩ := 𝒢 (j + n)) (P := P)
    (fun ω => mask ω * S (n + 1) ω) ((hprev.mono (𝒢.le _) le_rfl).aemeasurable)
  have hself := condLExp_eq_self (𝒢.le (j + n)) P hprev
  have hpull := condLExp_mul_of_measurable_left (P := P) (𝒢.le (j + n)) hmask
    ((hS (n + 1)).mono (𝒢.le _) le_rfl).aemeasurable
  filter_upwards [hadd, hpull, hstep n] with ω haddω hpullω hstepω
  simp only [Pi.add_apply, hself, hpullω] at haddω
  rw [haddω]
  by_cases hω : σ ω ≤ n
  · simp [mask, s, hω]
  · have hbefore : (n : ℕ∞) < σ ω := lt_of_not_ge hω
    simpa [mask, s, hω, T, min_eq_right hbefore.le] using hstepω hbefore

/-- Conditional optional stopping under a one-step bound on paths that have yet to stop. -/
theorem condLExp_stoppedValue_le {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] (𝒢 : Filtration ℕ m₀) (j : ℕ)
    (S : ℕ → Ω → ℝ≥0∞) (hS : ∀ n, Measurable[𝒢 (j + n)] (S n))
    (σ : Ω → ℕ∞) (hσ : ∀ n : ℕ, MeasurableSet[𝒢 (j + n)] {ω | σ ω ≤ n})
    (hstep : ∀ n : ℕ, ∀ᵐ ω ∂P, (n : ℕ∞) < σ ω →
      condLExp (𝒢 (j + n)) P (S (n + 1)) ω ≤ S n ω) :
    condLExp (𝒢 j) P ({ω | σ ω ≠ ⊤}.indicator fun ω => S (σ ω).toNat ω) ≤ᵐ[P] S 0 := by
  let T : ℕ → Ω → ℝ≥0∞ := fun n ω => S (min (σ ω) (n : ℕ∞)).toNat ω
  have hT : ∀ n, Measurable[𝒢 (j + n)] (T n) := measurable_stoppedProcess 𝒢 j S hS σ hσ
  have hbounded (n : ℕ) : condLExp (𝒢 j) P (T n) ≤ᵐ[P] S 0 := by
    simpa only [T, ENat.natCast_zero, min_eq_right (zero_le (α := ℕ∞)), ENat.toNat_zero] using
      condLExp_le_of_condLExp_succ_le 𝒢 j T hT
        (condLExp_stoppedProcess_succ_le 𝒢 j S hS σ hσ hstep) n
  let V : Ω → ℝ≥0∞ := {ω | σ ω ≠ ⊤}.indicator fun ω => S (σ ω).toNat ω
  let U : ℕ → Ω → ℝ≥0∞ := fun n => {ω | σ ω ≤ n}.indicator V
  have hU (n : ℕ) : U n = {ω | σ ω ≤ n}.indicator (T n) := by
    apply Set.indicator_congr
    intro ω hω
    have hle : σ ω ≤ n := hω
    have hfinite : σ ω ≠ ⊤ := (hle.trans_lt (ENat.natCast_lt_top n)).ne
    simp [V, T, hfinite, min_eq_left hle]
  have hUmeas (n : ℕ) : Measurable[m₀] (U n) := by
    rw [hU n]
    exact ((hT n).indicator (hσ n)).mono (𝒢.le _) le_rfl
  have hUbound (n : ℕ) : condLExp (𝒢 j) P (U n) ≤ᵐ[P] S 0 := by
    have hle : U n ≤ T n := by
      rw [hU n]
      exact Set.indicator_le_self _ _
    exact (condLExp_mono (ae_of_all P hle)).trans (hbounded n)
  have hUmono : Monotone U := by
    intro a b hab
    exact Set.indicator_le_indicator_of_subset
      (fun ω h => (show σ ω ≤ a from h).trans (ENat.natCast_le_natCast.mpr hab)) (fun _ => zero_le)
  have hV : V = fun ω => ⨆ n, U n ω := by
    funext ω
    refine le_antisymm ?_ (iSup_le fun n => Set.indicator_le_self _ _ ω)
    by_cases hfinite : σ ω ≠ ⊤
    · have hle : σ ω ≤ ((σ ω).toNat : ℕ∞) := (ENat.natCast_toNat hfinite).ge
      calc
        V ω = U (σ ω).toNat ω := (Set.indicator_of_mem hle _).symm
        _ ≤ ⨆ n, U n ω := le_iSup (fun n => U n ω) (σ ω).toNat
    · simp [V, hfinite]
  -- Establish conditional monotone convergence using the defining set integrals.
  have hlim : (fun ω => ⨆ n, condLExp (𝒢 j) P (U n) ω) =ᵐ[P] condLExp (𝒢 j) P V := by
    refine ae_eq_condLExp (𝒢.le j) P V
      (Measurable.iSup fun n => measurable_condLExp (𝒢 j) P (U n)) fun s hs => ?_
    have hcondMono (n : ℕ) : condLExp (𝒢 j) P (U n) ≤ᵐ[P.restrict s]
        condLExp (𝒢 j) P (U (n + 1)) :=
      ae_restrict_of_ae (condLExp_mono (ae_of_all P (hUmono (Nat.le_succ n))))
    calc
      (∫⁻ ω in s, ⨆ n, condLExp (𝒢 j) P (U n) ω ∂P) =
          ⨆ n, ∫⁻ ω in s, condLExp (𝒢 j) P (U n) ω ∂P :=
        lintegral_iSup_ae (fun n => measurable_condLExp' (𝒢 j) P (U n)) hcondMono
      _ = ⨆ n, ∫⁻ ω in s, U n ω ∂P := by simp_rw [setLIntegral_condLExp (𝒢.le j) P _ hs]
      _ = ∫⁻ ω in s, V ω ∂P := by rw [hV, lintegral_iSup hUmeas hUmono]
  filter_upwards [hlim, ae_all_iff.mpr hUbound] with ω hlimω hboundω
  exact hlimω.symm.trans_le (iSup_le hboundω)

/-- Stop at the first exit from `Z > R` or at the shifted horizon, whichever comes first. -/
private theorem exists_excursionStoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (𝒢 : Filtration ℕ mΩ) {R : ℝ} {Z : ℕ → Ω → ℝ}
    (hZ : ∀ m, Measurable[𝒢 m] (Z m)) (j : ℕ) (M : Ω → ℕ∞)
    (hM : ∀ n : ℕ, MeasurableSet[𝒢 n] {ω | M ω ≤ n}) (hj : ∀ ω, (j : ℕ∞) ≤ M ω) :
    ∃ σ : Ω → ℕ∞, (∀ n : ℕ, MeasurableSet[𝒢 (j + n)] {ω | σ ω ≤ n}) ∧
      (∀ n : ℕ, ∀ ω, (n : ℕ∞) < σ ω → R < Z (j + n) ω) ∧
      ∀ ω, M ω ≠ ⊤ → (∀ k : ℕ, j ≤ k → (k : ℕ∞) ≤ M ω → R < Z k ω) →
        σ ω ≠ ⊤ ∧ (σ ω).toNat = (M ω).toNat - j ∧ j + (σ ω).toNat = (M ω).toNat := by
  classical
  let ν : Ω → ℕ∞ := fun ω =>
    if h : ∃ k : ℕ, Z (j + k) ω ≤ R then (Nat.find h : ℕ∞) else ⊤
  have hν (ω : Ω) (n : ℕ) : ν ω ≤ n ↔ ∃ k ≤ n, Z (j + k) ω ≤ R := by
    by_cases h : ∃ k : ℕ, Z (j + k) ω ≤ R
    · simp only [ν, dite_eq_left h, ENat.natCast_le_natCast]
      exact ⟨fun hn => ⟨_, hn, Nat.find_spec h⟩,
        fun ⟨_, hkn, hk⟩ => (Nat.find_min' h hk).trans hkn⟩
    · simp only [ν, dite_eq_right h, top_le_iff, ENat.natCast_ne_top, false_iff]
      exact fun ⟨k, _, hk⟩ => h ⟨k, hk⟩
  refine ⟨fun ω => min (ν ω) (M ω - j), ?_, ?_, ?_⟩
  · intro n
    have hset : {ω | ν ω ≤ n} = ⋃ k : {k : ℕ // k ≤ n}, {ω | Z (j + k.val) ω ≤ R} := by
      ext ω
      simp [hν, Subtype.exists]
    have hνmeas : MeasurableSet[𝒢 (j + n)] {ω | ν ω ≤ n} := by
      rw [hset]
      exact MeasurableSet.iUnion fun k =>
        measurableSet_le ((hZ _).mono (𝒢.mono (Nat.add_le_add_left k.property j)) le_rfl)
          measurable_const
    have hmin : {ω | min (ν ω) (M ω - j) ≤ (n : ℕ∞)} =
        {ω | ν ω ≤ n} ∪ {ω | M ω ≤ ((j + n : ℕ) : ℕ∞)} := by
      ext ω
      simp [min_le_iff, tsub_le_iff_right, add_comm]
    rw [hmin]
    exact hνmeas.union (hM (j + n))
  · intro n ω h
    exact lt_of_not_ge fun hz => ((lt_min_iff.mp h).1.not_ge) ((hν ω n).mpr ⟨n, le_rfl, hz⟩)
  · intro ω hfinite habove
    let n := (M ω).toNat - j
    have hMcast := ENat.natCast_toNat hfinite
    have hjn : j + n = (M ω).toNat := Nat.add_sub_of_le (ENat.toNat_le_toNat (hj ω) hfinite)
    have hshift : M ω - j = (n : ℕ∞) := by
      rw [← hMcast, ← ENat.natCast_sub]
    have hbefore : (n : ℕ∞) < ν ω := by
      refine lt_of_not_ge fun h => ?_
      obtain ⟨k, hkn, hk⟩ := (hν ω n).mp h
      have htime : ((j + k : ℕ) : ℕ∞) ≤ M ω := by
        rw [← hMcast, ← hjn]
        exact ENat.natCast_le_natCast.mpr (Nat.add_le_add_left hkn j)
      exact (habove (j + k) (Nat.le_add_right j k) htime).not_ge hk
    dsimp only
    rw [hshift, min_eq_right hbefore.le, ENat.toNat_natCast]
    exact ⟨ENat.natCast_ne_top n, rfl, hjn⟩

private theorem condLExp_excursion_zH_step {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ}
    {p α β R : ℝ} (hp : 0 < p) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hβα : β * p = α)
    (hR : 1 ≤ R) (hZ : ∀ m, Measurable[𝒢 m] (Z m))
    (hstep : ∀ m, ∀ᵐ ω ∂P, R < Z m ω →
      condLExp (𝒢 m) P (fun ω' => ENNReal.ofReal (Z (m + 1) ω' ^ p)) ω ≤
        ENNReal.ofReal (Z m ω ^ p - Z m ω ^ (p - α))) (j n : ℕ) :
    ∀ᵐ ω ∂P, R < Z (j + n) ω → condLExp (𝒢 (j + n)) P
      (fun ω' => zH β (n + 1) (ENNReal.ofReal (Z (j + (n + 1)) ω' ^ p))) ω ≤
        zH β n (ENNReal.ofReal (Z (j + n) ω ^ p)) := by
  have hX : Measurable fun ω => ENNReal.ofReal (Z (j + (n + 1)) ω ^ p) :=
    (((hZ _).mono (𝒢.le _) le_rfl).pow_const p).ennreal_ofReal
  obtain ⟨a, b, hab⟩ := zH_eq_iInf_affine hβ0 hβ1 (n + 1)
  have hJ := condLExp_comp_le_of_eq_iInf_affine (P := P) (𝒢.le (j + n)) a b hab hX.aemeasurable
  filter_upwards [hJ, hstep (j + n)] with ω hJω hstepω hz
  refine hJω.trans ((zH_monotone hβ0 _ (hstepω hz)).trans ?_)
  rw [← hβα]
  exact zH_succ_ofReal_le hβ0 hβ1 hp n (hR.trans hz.le)

/-- Use the above-threshold indicator so the power comparison uses only positive bases. -/
private theorem condLExp_excursion_rpow_step {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ}
    {p r α R : ℝ} (hp : 0 < p) (hr0 : 0 < r) (hrp : r < p) (hR : 1 ≤ R)
    (hZ : ∀ m, Measurable[𝒢 m] (Z m))
    (hstep : ∀ m, ∀ᵐ ω ∂P, R < Z m ω →
      condLExp (𝒢 m) P (fun ω' => ENNReal.ofReal (Z (m + 1) ω' ^ p)) ω ≤
        ENNReal.ofReal (Z m ω ^ p - Z m ω ^ (p - α))) (m : ℕ) :
    ∀ᵐ ω ∂P, R < Z m ω → condLExp (𝒢 m) P
      ({ω' | R < Z (m + 1) ω'}.indicator fun ω' => ENNReal.ofReal (Z (m + 1) ω' ^ r)) ω ≤
        ENNReal.ofReal (Z m ω ^ r) := by
  have hθ0 : 0 < r / p := div_pos hr0 hp
  have hθ1 : r / p ≤ 1 := (div_le_one hp).mpr hrp.le
  have hpow (z : ℝ) (hz : 0 ≤ z) :
      ENNReal.ofReal (z ^ p) ^ (r / p) = ENNReal.ofReal (z ^ r) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hz p) hθ0.le, ← Real.rpow_mul hz,
      mul_div_cancel₀ r hp.ne']
  let X : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Z (m + 1) ω ^ p)
  have hX : Measurable X := (((hZ _).mono (𝒢.le _) le_rfl).pow_const p).ennreal_ofReal
  have hle : ({ω | R < Z (m + 1) ω}.indicator fun ω => ENNReal.ofReal (Z (m + 1) ω ^ r)) ≤
      fun ω => X ω ^ (r / p) := by
    intro ω
    by_cases hz : R < Z (m + 1) ω
    · rw [Set.indicator_of_mem (show ω ∈ {ω | R < Z (m + 1) ω} from hz)]
      exact (hpow _ (by linarith)).ge
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | R < Z (m + 1) ω} from hz)]
      exact zero_le
  have hJ := condLExp_rpow_le (P := P) (𝒢.le m) hθ0 hθ1 hX.aemeasurable
  have hmono := condLExp_mono (mΩ := 𝒢 m) (ae_of_all P hle)
  filter_upwards [hmono.trans hJ, hstep m] with ω hJω hstepω hz
  have hz0 : 0 ≤ Z m ω := by linarith
  refine hJω.trans ((ENNReal.rpow_le_rpow ?_ hθ0.le).trans_eq (hpow _ hz0))
  exact (hstepω hz).trans (ENNReal.ofReal_le_ofReal (sub_le_self _ (Real.rpow_nonneg hz0 _)))

private theorem excursion_weighted_rpow_le {β p r z : ℝ} (hβ0 : 0 < β) (hr0 : 0 < r)
    (hrp : r < p) (hz : 1 ≤ z) (n : ℕ) :
    ENNReal.ofReal (((n : ℝ) + 1) ^ ((p - r) / (β * p)) * z ^ r) ≤
      ENNReal.ofReal (max 1 ((2 / β) ^ ((p - r) / (β * p)))) * zH β n (ENNReal.ofReal (z ^ p)) := by
  set γ : ℝ := (p - r) / (β * p)
  have hp := hr0.trans hrp
  have hγ : 0 < γ := div_pos (sub_pos.mpr hrp) (mul_pos hβ0 hp)
  have hz0 : 0 ≤ z := zero_le_one.trans hz
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hB1 : 1 ≤ max 1 ((2 / β) ^ γ) := le_max_left _ _
    rw [Nat.cast_zero, zero_add, Real.one_rpow, one_mul, zH_zero hβ0,
      ← ENNReal.ofReal_mul (zero_le_one.trans hB1)]
    exact ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow_of_exponent_le hz hrp.le).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg hz0 _) hB1))
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hfactor : ((n : ℝ) + 1) ^ γ ≤ (2 / β) ^ γ * (β * n) ^ γ := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ hγ.le
      rw [← mul_assoc, div_mul_cancel₀ _ hβ0.ne']
      linarith
    calc
      _ ≤ ENNReal.ofReal ((2 / β) ^ γ * (z ^ r * (β * n) ^ γ)) := by
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ ((2 / β) ^ γ * (β * n) ^ γ) * z ^ r :=
            mul_le_mul_of_nonneg_right hfactor (Real.rpow_nonneg hz0 _)
          _ = _ := by ring
      _ ≤ _ := by
        rw [ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _))
          (zH_ofReal_rpow_ge hβ0 hr0 hrp n hz0)

/-- Internal (L3864–3887): excursion bounds above `R` up to a stopping time `M ≥ j`.
The event is `{ν_j > M, M < ∞}` with `ν_j` the first time `≥ j` at which `Z ≤ R`.
Not a source statement. -/
theorem zLemma_random_excursion {p r α R : ℝ} (hp : 0 < p) (hr0 : 0 < r) (hrp : r < p)
    (hα0 : 0 < α) (hαp : α ≤ p) (hR : 1 ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
      [IsProbabilityMeasure P] (𝒢 : Filtration ℕ mΩ) (Z : ℕ → Ω → ℝ),
      (∀ m, Measurable[𝒢 m] (Z m)) →
      (∀ m, ∀ᵐ ω ∂P, R < Z m ω →
        condLExp (𝒢 m) P (fun ω' => ENNReal.ofReal (Z (m + 1) ω' ^ p)) ω ≤
          ENNReal.ofReal (Z m ω ^ p - Z m ω ^ (p - α))) →
      ∀ (j : ℕ) (M : Ω → ℕ∞), (∀ n : ℕ, MeasurableSet[𝒢 n] {ω | M ω ≤ n}) →
        (∀ ω, (j : ℕ∞) ≤ M ω) →
        (∀ᵐ ω ∂P, condLExp (𝒢 j) P
            ({ω' | M ω' ≠ ⊤ ∧ ∀ k : ℕ, j ≤ k → (k : ℕ∞) ≤ M ω' → R < Z k ω'}.indicator
              fun ω' => ENNReal.ofReal (Z (M ω').toNat ω' ^ r)) ω ≤
            ENNReal.ofReal (Z j ω ^ r)) ∧
        (∀ᵐ ω ∂P, condLExp (𝒢 j) P
            ({ω' | M ω' ≠ ⊤ ∧ ∀ k : ℕ, j ≤ k → (k : ℕ∞) ≤ M ω' → R < Z k ω'}.indicator
              fun ω' => ENNReal.ofReal
                ((((M ω').toNat - j : ℕ) + 1 : ℝ) ^ ((p - r) / α) * Z (M ω').toNat ω' ^ r)) ω ≤
            ENNReal.ofReal (B * Z j ω ^ p)) := by
  let β := α / p
  let γ := (p - r) / α
  let B := max 1 ((2 / β) ^ γ)
  have hβ0 : 0 < β := div_pos hα0 hp
  have hβ1 : β ≤ 1 := (div_le_one hp).mpr hαp
  have hβα : β * p = α := div_mul_cancel₀ α hp.ne'
  have hB : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
  refine ⟨B, hB, ?_⟩
  intro Ω mΩ P _ 𝒢 Z hZ hstep j M hM hj
  obtain ⟨σ, hσ, hbefore, htime⟩ := exists_excursionStoppingTime 𝒢 hZ j M hM hj
  let S : ℕ → Ω → ℝ≥0∞ := fun n ω => zH β n (ENNReal.ofReal (Z (j + n) ω ^ p))
  let U : ℕ → Ω → ℝ≥0∞ := fun n =>
    {ω | R < Z (j + n) ω}.indicator fun ω => ENNReal.ofReal (Z (j + n) ω ^ r)
  have hS (n : ℕ) : Measurable[𝒢 (j + n)] (S n) :=
    (zH_monotone hβ0 n).measurable.comp ((hZ _).pow_const p).ennreal_ofReal
  have hU (n : ℕ) : Measurable[𝒢 (j + n)] (U n) :=
    ((hZ _).pow_const r).ennreal_ofReal.indicator (measurableSet_lt measurable_const (hZ _))
  have hSstop := condLExp_stoppedValue_le (P := P) 𝒢 j S hS σ hσ (fun n => by
    filter_upwards [condLExp_excursion_zH_step hp hβ0 hβ1 hβα hR hZ hstep j n] with ω h hω
    exact h (hbefore n ω hω))
  have hUstop := condLExp_stoppedValue_le (P := P) 𝒢 j U hU σ hσ (fun n => by
    filter_upwards [condLExp_excursion_rpow_step hp hr0 hrp hR hZ hstep (j + n)] with ω h hω
    have hz := hbefore n ω hω
    simpa only [U, Nat.add_assoc, Set.indicator_of_mem
      (show ω ∈ {ω | R < Z (j + n) ω} from hz)] using h hz)
  let E : Set Ω := {ω | M ω ≠ ⊤ ∧ ∀ k : ℕ, j ≤ k → (k : ℕ∞) ≤ M ω → R < Z k ω}
  let V : Ω → ℝ≥0∞ := {ω | σ ω ≠ ⊤}.indicator fun ω => S (σ ω).toNat ω
  have habove (ω : Ω) (hω : ω ∈ E) : R < Z (M ω).toNat ω := by
    exact hω.2 _ (ENat.toNat_le_toNat (hj ω) hω.1) (ENat.natCast_toNat hω.1).le
  constructor
  · have hle : E.indicator (fun ω => ENNReal.ofReal (Z (M ω).toNat ω ^ r)) ≤
        {ω | σ ω ≠ ⊤}.indicator fun ω => U (σ ω).toNat ω := by
      intro ω
      by_cases hω : ω ∈ E
      · obtain ⟨hfinite, _, hindex⟩ := htime ω hω.1 hω.2
        simp [U, hω, hfinite, hindex, habove ω hω]
      · rw [Set.indicator_of_notMem hω]
        exact zero_le
    refine (condLExp_mono (ae_of_all P hle)).trans (hUstop.trans ?_)
    exact ae_of_all P fun ω => by
      simpa only [U, Nat.add_zero] using Set.indicator_le_self
        {ω | R < Z j ω} (fun ω => ENNReal.ofReal (Z j ω ^ r)) ω
  · have hle : E.indicator (fun ω => ENNReal.ofReal
        ((((M ω).toNat - j : ℕ) + 1 : ℝ) ^ γ * Z (M ω).toNat ω ^ r)) ≤ ENNReal.ofReal B • V := by
      intro ω
      by_cases hω : ω ∈ E
      · obtain ⟨hfinite, hdur, hindex⟩ := htime ω hω.1 hω.2
        have hweight := excursion_weighted_rpow_le hβ0 hr0 hrp (hR.trans (habove ω hω).le)
          (σ ω).toNat
        rw [hβα] at hweight
        simp only [Set.indicator_of_mem hω, Pi.smul_apply, smul_eq_mul, V,
          Set.indicator_of_mem (show ω ∈ {ω | σ ω ≠ ⊤} from hfinite), S]
        rw [hindex, ← hdur]
        exact hweight
      · rw [Set.indicator_of_notMem hω]
        exact zero_le
    have hmono := condLExp_mono (mΩ := 𝒢 j) (ae_of_all P hle)
    have hpull :=
      condLExp_smul' (P := P) (mΩ := 𝒢 j) V (c := ENNReal.ofReal B) ENNReal.ofReal_ne_top
    filter_upwards [hmono, hpull, hSstop] with ω hmonoω hpullω hSω
    rw [hpullω] at hmonoω
    simp only [Pi.smul_apply, smul_eq_mul] at hmonoω
    rw [ENNReal.ofReal_mul hB]
    exact hmonoω.trans (mul_le_mul' le_rfl (by simpa [S, zH_zero hβ0] using hSω))

end YangMillsGlobal

end
