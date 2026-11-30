/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.Process.Filtration
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import YangMillsGlobal.Frozen.Prelim.SupermartingaleZ
import YangMillsGlobal.Probability.CondLExp
import YangMillsGlobal.Probability.ConditionalMoments

/-! # Perturbed supermartingale bound

* `xSup_decay_comparison` proves the decay comparison for the corrected process (L3821–3825).
* `xSup_corrected_process` gives the internal corrected-process reduction (L3789–3825).
* `x_supermartingale_bound` proves Proposition `prelim:prop-X-supermartingale`
  (L3630–3654, proof L3789–3837) using the frozen Z-lemma `supermartingale_Z_bound`.
-/

public section

namespace YangMillsGlobal

/-- Internal proof lemma (L3821–3825). The truncated drift and the correction term
control the decay at `X + 2 * W`. -/
theorem xSup_decay_comparison {c ε X D W : ℝ} (hc : 0 < c) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hX : 10 ≤ X) (hW : 0 ≤ W) (hD : c * Real.sqrt X / Real.log X ≤ D) :
    min c 1 * (1 - ε) / Real.sqrt 3 * (Real.sqrt (X + 2 * W) / Real.log (X + 2 * W)) ≤
      (1 - ε) * min D X + W := by
  let Z := X + 2 * W
  change min c 1 * (1 - ε) / Real.sqrt 3 * (Real.sqrt Z / Real.log Z) ≤
    (1 - ε) * min D X + W
  have hX_pos : 0 < X := by linarith
  have hXZ : X ≤ Z := by
    dsimp [Z]
    linarith
  have hlogX : 1 ≤ Real.log X := by
    apply (Real.le_log_iff_exp_le hX_pos).2
    linarith [Real.exp_one_lt_three]
  have hlogX_pos : 0 < Real.log X := zero_lt_one.trans_le hlogX
  have hlogXZ : Real.log X ≤ Real.log Z := Real.log_le_log hX_pos hXZ
  have hε_nonneg : 0 ≤ 1 - ε := sub_nonneg.mpr hε₁.le
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  by_cases hWX : W ≤ X
  · have hZ_le : Z ≤ 3 * X := by
      dsimp [Z]
      linarith
    have hratioZ : Real.sqrt Z / Real.log Z ≤ Real.sqrt 3 * (Real.sqrt X / Real.log X) := by
      calc
        _ ≤ Real.sqrt Z / Real.log X :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg Z) hlogX_pos hlogXZ
        _ ≤ Real.sqrt (3 * X) / Real.log X :=
          div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hZ_le) hlogX_pos.le
        _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), mul_div_assoc]
    have hratioX_nonneg : 0 ≤ Real.sqrt X / Real.log X :=
      div_nonneg (Real.sqrt_nonneg X) hlogX_pos.le
    have hratioX_le : Real.sqrt X / Real.log X ≤ X := by
      refine (div_le_self (Real.sqrt_nonneg X) hlogX).trans ((Real.sqrt_le_left hX_pos.le).2 ?_)
      simpa [pow_two] using mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ X by linarith) hX_pos.le
    have hminDX : min c 1 * (Real.sqrt X / Real.log X) ≤ min D X := by
      refine le_min ?_ ?_
      · calc
          _ ≤ c * (Real.sqrt X / Real.log X) :=
            mul_le_mul_of_nonneg_right (min_le_left c 1) hratioX_nonneg
          _ = c * Real.sqrt X / Real.log X := by rw [mul_div_assoc]
          _ ≤ D := hD
      · exact (mul_le_of_le_one_left hratioX_nonneg (min_le_right c 1)).trans hratioX_le
    have hcoeff_nonneg : 0 ≤ min c 1 * (1 - ε) / Real.sqrt 3 :=
      div_nonneg (mul_nonneg (le_min hc.le zero_le_one) hε_nonneg) hsqrt3.le
    calc
      _ ≤ min c 1 * (1 - ε) / Real.sqrt 3 * (Real.sqrt 3 * (Real.sqrt X / Real.log X)) :=
        mul_le_mul_of_nonneg_left hratioZ hcoeff_nonneg
      _ = (1 - ε) * (min c 1 * (Real.sqrt X / Real.log X)) := by
        rw [← mul_assoc, div_mul_cancel₀ _ hsqrt3.ne', mul_comm (min c 1) (1 - ε), mul_assoc]
      _ ≤ (1 - ε) * min D X := mul_le_mul_of_nonneg_left hminDX hε_nonneg
      _ ≤ _ := le_add_of_nonneg_right hW
  · have hXW : X < W := lt_of_not_ge hWX
    have hZ_le : Z ≤ 3 * W := by
      dsimp [Z]
      linarith
    have hlogZ : 1 ≤ Real.log Z := hlogX.trans hlogXZ
    have hcoeff_le : min c 1 * (1 - ε) / Real.sqrt 3 ≤ 1 := by
      apply (div_le_one hsqrt3).2
      calc
        _ ≤ 1 - ε := mul_le_of_le_one_left hε_nonneg (min_le_right c 1)
        _ ≤ 1 := sub_le_self _ hε₀
        _ ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
    have hD_nonneg : 0 ≤ D :=
      (div_nonneg (mul_nonneg hc.le (Real.sqrt_nonneg X)) hlogX_pos.le).trans hD
    calc
      _ ≤ Real.sqrt Z / Real.log Z :=
        mul_le_of_le_one_left (div_nonneg (Real.sqrt_nonneg Z) (zero_le_one.trans hlogZ)) hcoeff_le
      _ ≤ Real.sqrt Z := div_le_self (Real.sqrt_nonneg Z) hlogZ
      _ ≤ Real.sqrt (3 * W) := Real.sqrt_le_sqrt hZ_le
      _ ≤ W := by
        apply (Real.sqrt_le_left hW).2
        simpa [pow_two] using mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ W by linarith) hW
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hε_nonneg (le_min hD_nonneg hX_pos.le))

open MeasureTheory
open scoped ENNReal Topology

/-- Internal (L3789–3825): the corrected process `Z_m = X_m + 2 W_m`,
`W_m = E[(Y_{m+1} - ε D_m)_+^p | 𝒢_m]^{1/p}`, satisfies the Z-lemma recursion with
`c' = min c 1 * (1 - ε) / √3` and `K' = K + 2 K^{1/p}`. Not a source statement. -/
theorem xSup_corrected_process (ε c p K : ℝ) (hp : 1 ≤ p) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hc : 0 < c) (hK : 1 ≤ K)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (𝒢 : Filtration ℕ mΩ) (X Y D : ℕ → Ω → ℝ)
    (hX : ∀ m, Measurable[𝒢 m] (X m)) (hY : ∀ m, Measurable[𝒢 m] (Y m))
    (hD : ∀ m, Measurable[𝒢 m] (D m))
    (hX10 : ∀ᵐ ω ∂P, ∀ m, 10 ≤ X m ω) (hY0 : ∀ᵐ ω ∂P, 0 ≤ Y 0 ω)
    (hrec : ∀ᵐ ω ∂P, ∀ m, X (m + 1) ω ≤ X m ω - D m ω + Y (m + 1) ω + K)
    (hdecay : ∀ᵐ ω ∂P, ∀ m, c * Real.sqrt (X m ω) / Real.log (X m ω) ≤ D m ω)
    (hfluct : ∀ m, ∀ᵐ ω ∂P,
      condLExp (𝒢 m) P (fun ω' => ENNReal.ofReal (Y (m + 2) ω' - ε * D (m + 1) ω') ^ p) ω ≤
        ENNReal.ofReal K)
    (hinit : ∀ᵐ ω ∂P,
      condLExp (𝒢 0) P (fun ω' => ENNReal.ofReal (Y 1 ω' - ε * D 0 ω') ^ p) ω ≤
        ENNReal.ofReal (Y 0 ω) ^ p) :
    ∃ Z : ℕ → Ω → ℝ, (∀ m, Measurable[𝒢 m] (Z m)) ∧
      (∀ᵐ ω ∂P, ∀ m, X m ω ≤ Z m ω) ∧
      (∀ᵐ ω ∂P, Z 0 ω ≤ X 0 ω + 2 * Y 0 ω) ∧
      (∀ m, ∀ᵐ ω ∂P,
        condLExp (𝒢 m) P (fun ω' => ENNReal.ofReal (Z (m + 1) ω' ^ p)) ω ^ (1 / p) ≤
          ENNReal.ofReal (Z m ω - min c 1 * (1 - ε) / Real.sqrt 3 * Real.sqrt (Z m ω) /
            Real.log (Z m ω) + (K + 2 * K ^ (1 / p)))) := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hroot : 0 ≤ 1 / p := by positivity
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hε : 0 ≤ 1 - ε := sub_nonneg.mpr hε₁.le
  have hp_cancel : p * (1 / p) = 1 := mul_one_div_cancel hp₀.ne'
  have hpow_cancel : (1 / p) * p = 1 := by rw [mul_comm, hp_cancel]
  -- U m is the positive fluctuation at time m + 1.
  let U (m : ℕ) (ω : Ω) := ENNReal.ofReal (Y (m + 1) ω - ε * D m ω)
  let V (m : ℕ) (ω : Ω) := X m ω - (1 - ε) * min (D m ω) (X m ω) + K
  let moment (m : ℕ) (A : Ω → ℝ≥0∞) (ω : Ω) :=
    condLExp (𝒢 m) P (fun ω' => A ω' ^ p) ω ^ (1 / p)
  let W (m : ℕ) := moment m (U m)
  let Z (m : ℕ) (ω : Ω) := X m ω + 2 * (W m ω).toReal
  have hU (m : ℕ) : Measurable[mΩ] (U m) :=
    (((hY (m + 1)).mono (𝒢.le _) le_rfl).sub
      (measurable_const.mul ((hD m).mono (𝒢.le _) le_rfl))).ennreal_ofReal
  have hV (m : ℕ) : Measurable[𝒢 m] (V m) :=
    ((hX m).sub (measurable_const.mul ((hD m).min (hX m)))).add measurable_const
  have hW (m : ℕ) : Measurable[𝒢 m] (W m) :=
    (measurable_condLExp _ _ _).pow_const _
  have hWzero : ∀ᵐ ω ∂P, W 0 ω ≤ ENNReal.ofReal (Y 0 ω) := by
    filter_upwards [hinit] with ω hω
    change moment 0 (U 0) ω ≤ _
    have h := ENNReal.rpow_le_rpow hω hroot
    rwa [← ENNReal.rpow_mul, hp_cancel, ENNReal.rpow_one] at h
  have hWpow (m : ℕ) :
      (fun ω => W m ω ^ p) = condLExp (𝒢 m) P (fun ω => U m ω ^ p) := by
    funext ω
    simp only [W, moment, ← ENNReal.rpow_mul, hpow_cancel, ENNReal.rpow_one]
  have hWmoment (m : ℕ) : ∀ᵐ ω ∂P,
      condLExp (𝒢 m) P (fun ω' => W (m + 1) ω' ^ p) ω ≤ ENNReal.ofReal K := by
    rw [hWpow (m + 1)]
    filter_upwards [condLExp_condLExp_of_le (P := P) (𝒢.mono (Nat.le_succ m))
      (𝒢.le (m + 1)) (fun ω => U (m + 1) ω ^ p), hfluct m] with ω htower hω
    exact htower.le.trans hω
  -- Integrating the tower bound gives a finite p-moment at each positive time.
  have hWfinite (m : ℕ) : ∀ᵐ ω ∂P, W m ω ≠ ⊤ := by
    cases m with
    | zero => exact hWzero.mono fun _ h => ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
    | succ m =>
      have hle : (∫⁻ ω, W (m + 1) ω ^ p ∂P) ≤ ENNReal.ofReal K := by
        rw [← lintegral_condLExp (𝒢.le m) P (fun ω => W (m + 1) ω ^ p)]
        simpa using lintegral_mono_ae (hWmoment m)
      have hfinite := ae_lt_top ((hW (m + 1)).mono (𝒢.le _) le_rfl |>.pow_const p)
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)
      exact hfinite.mono fun _ h => ((ENNReal.rpow_lt_top_iff_of_pos hp₀).1 h).ne
  refine ⟨Z, fun m => (hX m).add (measurable_const.mul (hW m).ennreal_toReal),
    Filter.Eventually.of_forall fun ω m =>
      le_add_of_nonneg_right (mul_nonneg (by norm_num) ENNReal.toReal_nonneg),
    ?_, ?_⟩
  · filter_upwards [hWzero, hY0] with ω hw hy
    have h := ENNReal.toReal_le_of_le_ofReal hy hw
    dsimp [Z]
    linarith
  intro m
  let Xenn (j : ℕ) (ω : Ω) := ENNReal.ofReal (X j ω)
  let Venn (ω : Ω) := ENNReal.ofReal (V m ω)
  let W₂ (ω : Ω) := (2 : ℝ≥0∞) * W (m + 1) ω
  have hXenn : Measurable[mΩ] (Xenn (m + 1)) :=
    ((hX (m + 1)).mono (𝒢.le _) le_rfl).ennreal_ofReal
  have hVenn : Measurable[𝒢 m] Venn := (hV m).ennreal_ofReal
  have hWnext : Measurable[mΩ] (W (m + 1)) := (hW (m + 1)).mono (𝒢.le _) le_rfl
  have hW₂ : Measurable[mΩ] W₂ := measurable_const.mul hWnext
  have hmono {A B : Ω → ℝ≥0∞} (h : A ≤ᵐ[P] B) : moment m A ≤ᵐ[P] moment m B := by
    have h' : (fun ω => A ω ^ p) ≤ᵐ[P] (fun ω => B ω ^ p) :=
      h.mono fun _ hω => ENNReal.rpow_le_rpow hω hp₀.le
    exact (condLExp_mono (mΩ := 𝒢 m) h').mono fun _ hω => ENNReal.rpow_le_rpow hω hroot
  have hXle : Xenn (m + 1) ≤ᵐ[P] fun ω => Venn ω + U m ω := by
    filter_upwards [hrec] with ω hω
    have htruncate := mul_le_mul_of_nonneg_left (min_le_left (D m ω) (X m ω)) hε
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
    dsimp [V]
    nlinarith only [hω m, htruncate]
  have hVself : moment m Venn = Venn := by
    funext ω
    dsimp [moment]
    rw [condLExp_eq_self (𝒢.le m) P (hVenn.pow_const p),
      ← ENNReal.rpow_mul, hp_cancel, ENNReal.rpow_one]
  have hXmoment : ∀ᵐ ω ∂P, moment m (Xenn (m + 1)) ω ≤ Venn ω + W m ω := by
    filter_upwards [hmono hXle, condLExp_rpow_add_le (𝒢.le m) hp
      (hVenn.mono (𝒢.le m) le_rfl).aemeasurable (hU m).aemeasurable] with ω hle hadd
    rw [← hVself]
    exact hle.trans hadd
  have hW₂moment : ∀ᵐ ω ∂P, moment m W₂ ω ≤ ENNReal.ofReal (2 * K ^ (1 / p)) := by
    have hscale := condLExp_smul (mΩ := 𝒢 m) (P := P) (fun ω => W (m + 1) ω ^ p)
      (hWnext.pow_const p).aemeasurable ((2 : ℝ≥0∞) ^ p)
    have hscaled : (fun ω => W₂ ω ^ p) =
        (2 : ℝ≥0∞) ^ p • (fun ω => W (m + 1) ω ^ p) := by
      funext ω
      exact ENNReal.mul_rpow_of_nonneg _ _ hp₀.le
    filter_upwards [hscale, hWmoment m] with ω hscaleω hbound
    dsimp only [moment]
    rw [hscaled, hscaleω, Pi.smul_apply, smul_eq_mul, ENNReal.mul_rpow_of_nonneg _ _ hroot,
      ← ENNReal.rpow_mul, hp_cancel, ENNReal.rpow_one,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_rpow_of_nonneg hK₀ hroot]
    norm_num only [ENNReal.ofReal_ofNat]
    exact mul_le_mul_right (ENNReal.rpow_le_rpow hbound hroot) _
  have hZle : (fun ω => ENNReal.ofReal (Z (m + 1) ω)) ≤ᵐ[P]
      fun ω => Xenn (m + 1) ω + W₂ ω := by
    filter_upwards with ω
    dsimp [Z, Xenn, W₂]
    refine ENNReal.ofReal_add_le.trans (add_le_add_right ?_ _)
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num only [ENNReal.ofReal_ofNat]
    exact mul_le_mul_right ENNReal.ofReal_toReal_le _
  have hZpow : (fun ω => ENNReal.ofReal (Z (m + 1) ω ^ p)) =ᵐ[P]
      fun ω => ENNReal.ofReal (Z (m + 1) ω) ^ p := by
    filter_upwards [hX10] with ω hω
    have hx : 0 ≤ X (m + 1) ω := by linarith [hω (m + 1)]
    have hz : 0 ≤ Z (m + 1) ω := add_nonneg hx (by positivity)
    exact (ENNReal.ofReal_rpow_of_nonneg hz hp₀.le).symm
  -- Minkowski for Z, followed by the bound for X and the tower estimate for W.
  filter_upwards [condLExp_congr_ae (mΩ := 𝒢 m) hZpow, hmono hZle,
    condLExp_rpow_add_le (𝒢.le m) hp hXenn.aemeasurable hW₂.aemeasurable,
    hXmoment, hW₂moment, hWfinite m, hX10, hdecay] with
      ω hZpowω hZleω hZadd hXm hW₂m hfin h10 hd
  have hx : 0 ≤ X m ω := by linarith [h10 m]
  have hV₀ : 0 ≤ V m ω := by
    have htrunc := (mul_le_mul_of_nonneg_left (min_le_right (D m ω) (X m ω)) hε).trans
      (mul_le_of_le_one_left hx (sub_le_self 1 hε₀))
    dsimp [V]
    linarith
  have hcomparison := xSup_decay_comparison hc hε₀ hε₁ (h10 m)
    (W := (W m ω).toReal) ENNReal.toReal_nonneg (hd m)
  rw [← mul_div_assoc] at hcomparison
  calc
    _ = moment m (fun ω' => ENNReal.ofReal (Z (m + 1) ω')) ω :=
      congrArg (fun t : ℝ≥0∞ => t ^ (1 / p)) hZpowω
    _ ≤ moment m (fun ω' => Xenn (m + 1) ω' + W₂ ω') ω := hZleω
    _ ≤ moment m (Xenn (m + 1)) ω + moment m W₂ ω := hZadd
    _ ≤ Venn ω + W m ω + ENNReal.ofReal (2 * K ^ (1 / p)) := add_le_add hXm hW₂m
    _ = ENNReal.ofReal (V m ω + (W m ω).toReal + 2 * K ^ (1 / p)) := by
      dsimp only [Venn]
      rw [ENNReal.ofReal_add (add_nonneg hV₀ ENNReal.toReal_nonneg) (by positivity),
        ENNReal.ofReal_add hV₀ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by dsimp [V, Z]; linarith only [hcomparison])

universe u

/-- Source: `Yang-Mills_Global.tex`, Proposition `prelim:prop-X-supermartingale`
(L3630–3654, proof L3789–3837). Conditional expectations are `condLExp` (R-001).
The pathwise premises (i), (ii) are read almost surely. The fluctuation premise for
`m ≥ 1` conditioned on `𝒢 (m - 1)` is written with `m + 1` in place of `m`,
using `Y (m + 2)`, `D (m + 1)` and `𝒢 m` for all `m ≥ 0`. -/
theorem x_supermartingale_bound (ε c p r K : ℝ) (hr : 1 ≤ r) (hp : r + 1 / 2 < p)
    (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hc : 0 < c) (hK : 1 ≤ K) :
    ∃ C : ℝ, ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
      (𝒢 : Filtration ℕ mΩ) (X Y D : ℕ → Ω → ℝ),
      (∀ m, Measurable[𝒢 m] (X m)) → (∀ m, Measurable[𝒢 m] (Y m)) →
      (∀ m, Measurable[𝒢 m] (D m)) →
      (∀ᵐ ω ∂P, ∀ m, 10 ≤ X m ω) → (∀ᵐ ω ∂P, 0 ≤ Y 0 ω) →
      (∀ᵐ ω ∂P, ∀ m, X (m + 1) ω ≤ X m ω - D m ω + Y (m + 1) ω + K) →
      (∀ᵐ ω ∂P, ∀ m, c * Real.sqrt (X m ω) / Real.log (X m ω) ≤ D m ω) →
      (∀ m, ∀ᵐ ω ∂P,
        condLExp (𝒢 m) P (fun ω' => ENNReal.ofReal (Y (m + 2) ω' - ε * D (m + 1) ω') ^ p) ω ≤
          ENNReal.ofReal K) →
      (∀ᵐ ω ∂P,
        condLExp (𝒢 0) P (fun ω' => ENNReal.ofReal (Y 1 ω' - ε * D 0 ω') ^ p) ω ≤
          ENNReal.ofReal (Y 0 ω) ^ p) →
      (∀ᵐ ω ∂P, ⨆ m, condLExp (𝒢 0) P (fun ω' => ENNReal.ofReal (X m ω' ^ r)) ω ≤
          ENNReal.ofReal (C * (X 0 ω ^ r + Y 0 ω ^ r + 1))) ∧
      (∀ᵐ ω ∂P, Filter.limsup
          (fun m => condLExp (𝒢 0) P (fun ω' => ENNReal.ofReal (X m ω' ^ r)) ω) Filter.atTop ≤
          ENNReal.ofReal C) := by
  have hp₁ : 1 ≤ p := by linarith
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hαrange : (1 : ℝ) / 2 < min (p - r) 1 := lt_min (by linarith) (by norm_num)
  obtain ⟨α, hα₀, hα⟩ := exists_between hαrange
  let c' := min c 1 * (1 - ε) / Real.sqrt 3
  let K' := K + 2 * K ^ (1 / p)
  have hc' : 0 < c' := div_pos (mul_pos (lt_min hc zero_lt_one) (sub_pos.mpr hε₁))
    (Real.sqrt_pos.mpr (by norm_num))
  have hK' : 1 ≤ K' := hK.trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨C₀, hC₀⟩ :=
    supermartingale_Z_bound.{u} c' K' p hc' hK' (by linarith) r α hr₀ (by linarith) hα₀ hα
  -- A nonnegative coefficient lets us replace the initial Z by its upper bound.
  let B := max C₀ 0
  let A : ℝ := 3 ^ (r - 1)
  let C := 2 * A + B
  have hB : 0 ≤ B := le_max_right _ _
  have hC₀B : C₀ ≤ B := le_max_left _ _
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hBC : B ≤ C := by dsimp [C]; linarith
  let γ := (p - r) / α
  have hγ : 0 < γ := div_pos (by linarith) (by linarith)
  refine ⟨C, ?_⟩
  intro Ω mΩ P _ 𝒢 X Y D hX hY hD hX10 hY0 hrec hdecay hfluct hinit
  obtain ⟨Z, hZ, hXZ, hZinit, hZrec⟩ :=
    xSup_corrected_process ε c p K hp₁ hε₀ hε₁ hc hK P 𝒢 X Y D
      hX hY hD hX10 hY0 hrec hdecay hfluct hinit
  have hZ10 : ∀ᵐ ω ∂P, ∀ m, 10 ≤ Z m ω := by
    filter_upwards [hX10, hXZ] with ω h10 hle using fun m => (h10 m).trans (hle m)
  let S (ω : Ω) := X 0 ω + 2 * Y 0 ω
  let M (m : ℕ) (ω : Ω) := condLExp (𝒢 0) P (fun ω' => ENNReal.ofReal (X m ω' ^ r)) ω
  have hbound : ∀ᵐ ω ∂P, ∀ m,
      M m ω ≤ ENNReal.ofReal (min (S ω ^ r) (B * S ω ^ p / ((m : ℝ) + 1) ^ γ) + B) := by
    refine ae_all_iff.2 fun m => ?_
    have hpoint : (fun ω => ENNReal.ofReal (X m ω ^ r)) ≤ᵐ[P]
        fun ω => ENNReal.ofReal (Z m ω ^ r) := by
      filter_upwards [hX10, hXZ] with ω h10 hle
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by linarith [h10 m]) (hle m) hr₀.le)
    filter_upwards [condLExp_mono (mΩ := 𝒢 0) hpoint,
      hC₀ P 𝒢 Z hZ hZ10 hZrec m, hZ10, hZinit] with ω hle hZm h10 hinitω
    have hz : 0 ≤ Z 0 ω := by linarith [h10 0]
    have hpowr := Real.rpow_le_rpow hz hinitω hr₀.le
    have hpowp := Real.rpow_le_rpow hz hinitω (zero_le_one.trans hp₁)
    have hmul : C₀ * Z 0 ω ^ p ≤ B * S ω ^ p :=
      (mul_le_mul_of_nonneg_right hC₀B (Real.rpow_nonneg hz _)).trans
        (mul_le_mul_of_nonneg_left hpowp hB)
    have hdiv := div_le_div_of_nonneg_right hmul
      (Real.rpow_nonneg (show 0 ≤ (m : ℝ) + 1 by positivity) γ)
    exact (hle.trans hZm).trans
      (ENNReal.ofReal_le_ofReal (add_le_add (min_le_min hpowr hdiv) hC₀B))
  constructor
  · filter_upwards [hbound, hX10, hY0] with ω hb h10 hy
    have hx : 0 ≤ X 0 ω := by linarith [h10 0]
    have hmean := (convexOn_rpow hr).2
      (show 3 * X 0 ω ∈ Set.Ici (0 : ℝ) from mul_nonneg (by norm_num) hx)
      (show 3 * Y 0 ω ∈ Set.Ici (0 : ℝ) from mul_nonneg (by norm_num) hy)
      (show 0 ≤ (1 : ℝ) / 3 by norm_num) (show 0 ≤ (2 : ℝ) / 3 by norm_num)
      (by norm_num : (1 : ℝ) / 3 + 2 / 3 = 1)
    simp only [smul_eq_mul] at hmean
    have hsum : (1 : ℝ) / 3 * (3 * X 0 ω) + 2 / 3 * (3 * Y 0 ω) = S ω := by
      dsimp [S]
      ring
    have h3 : (3 : ℝ) ^ r = 3 * A := calc
      _ = (3 : ℝ) ^ (1 + (r - 1)) := by rw [add_comm, sub_add_cancel]
      _ = _ := by rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one]
    rw [hsum, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hx,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hy, h3] at hmean
    have hS : S ω ^ r ≤ A * (X 0 ω ^ r + 2 * Y 0 ω ^ r) := by
      convert hmean using 1
      ring
    have hxpow := Real.rpow_nonneg hx r
    have hypow := Real.rpow_nonneg hy r
    refine iSup_le fun m => (hb m).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ S ω ^ r + B := add_le_add_left (min_le_left _ _) _
      _ ≤ A * (X 0 ω ^ r + 2 * Y 0 ω ^ r) + B := add_le_add_left hS _
      _ ≤ C * (X 0 ω ^ r + Y 0 ω ^ r + 1) := by
        dsimp [C]
        nlinarith only [mul_nonneg hA hxpow, mul_nonneg hB hxpow, mul_nonneg hB hypow, hA]
  · filter_upwards [hbound] with ω hb
    have hden : Filter.Tendsto (fun m : ℕ => ((m : ℝ) + 1) ^ γ)
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hγ).comp
        (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have hlimit : Filter.Tendsto (fun m : ℕ => B * S ω ^ p / ((m : ℝ) + 1) ^ γ + B)
        Filter.atTop (𝓝 B) := by
      simpa [div_eq_mul_inv] using (hden.inv_tendsto_atTop.const_mul (B * S ω ^ p)).add_const B
    calc
      _ ≤ Filter.limsup (fun m : ℕ =>
          ENNReal.ofReal (B * S ω ^ p / ((m : ℝ) + 1) ^ γ + B)) Filter.atTop :=
        Filter.limsup_le_limsup (Filter.Eventually.of_forall fun m =>
          (hb m).trans (ENNReal.ofReal_le_ofReal (add_le_add_left (min_le_right _ _) _)))
      _ = ENNReal.ofReal B := (ENNReal.tendsto_ofReal hlimit).limsup_eq
      _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal hBC

end YangMillsGlobal

end
