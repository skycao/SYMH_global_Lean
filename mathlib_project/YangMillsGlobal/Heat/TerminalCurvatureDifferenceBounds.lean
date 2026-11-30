/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.TerminalCurvatureDifference

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import YangMillsGlobal.Heat.CovariantGradientLocalization
import YangMillsGlobal.Heat.CurvatureGradientLocalization
import YangMillsGlobal.Heat.CurvatureKernelWordEvolution
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.HigherBackwardKernelWords
import YangMillsGlobal.Heat.HigherCovariantKernelGradients
import YangMillsGlobal.Heat.IteratedCovariantKernelGradients
import YangMillsGlobal.Heat.KernelCurvatureDifference
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.PositiveTimeKernelRepresentation
import YangMillsGlobal.Prelim.DiamagneticComparison
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantLateHessian

/-! # Terminal curvature difference bounds

The coupled word-energy estimate on a restarted slab in `Yang-Mills_Global.tex` L4492–4599,
the first- and second-order terminal bounds for the curved-minus-scalar kernel difference
with a Gaussian factor (L4350–4359, L4607–4647), and the common-data weighted gradient
comparison at order one (L4684–4707).
The common-data weighted bound at order zero uses the forced diamagnetic comparison
(L4684–4707).
-/

public section

namespace YangMillsGlobal.Proofs

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Topology
open scoped Interval

variable {n : ℕ} {𝔤 E V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem curvatureDifference_cutoff_rows_le {a c ρ scl L : ℝ} (hac : a < c)
    (hρ : 0 ≤ ρ) {k : ℕ} (hk : k = 1 ∨ k = 2) (J P : ℕ → ℝ → ℝ)
    (hJ : ∀ j, ContinuousOn (J j) (Icc a c)) (hP : ∀ j, ContinuousOn (P j) (Icc a c))
    (hJ₀ : ∀ j r, r ∈ Icc a c → 0 ≤ J j r) (hP₀ : ∀ j r, r ∈ Icc a c → 0 ≤ P j r) :
    let U := fun j r => J j r + scl ^ 2 * P j r
    let χ : ℝ := if k = 2 then 1 else 0
    let η := fun r => ρ * (r - a)
    U 0 c + η c * U 1 c + χ * η c ^ 2 * U 2 c +
        (∫ r in a..c, U 1 r + η r * U 2 r + χ * η r ^ 2 * U 3 r) ≤ L →
      ρ ^ k * ((c - a) ^ k * J k c) ≤ L ∧
        ρ ^ k * (∫ r in a..c, (r - a) ^ k * J (k + 1) r) ≤ L := by
  intro U χ η h
  let W (j : ℕ) (r : ℝ) := U j r + η r * U (j + 1) r + χ * η r ^ 2 * U (j + 2) r
  have hUc (j : ℕ) : ContinuousOn (U j) (Icc a c) :=
    (hJ j).add ((hP j).const_mul _)
  have hηc : Continuous η := continuous_const.mul (continuous_id.sub continuous_const)
  have hWc (j : ℕ) : ContinuousOn (W j) (Icc a c) := by
    dsimp only [W]
    exact ((hUc _).add (hηc.continuousOn.mul (hUc _))).add
      (((hηc.pow 2).const_mul χ).continuousOn.mul (hUc _))
  have hJU (j : ℕ) (r : ℝ) (hr : r ∈ Icc a c) : J j r ≤ U j r :=
    le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (hP₀ j r hr))
  have hselect (j : ℕ) (r : ℝ) (hr : r ∈ Icc a c) :
      η r ^ k * J (j + k) r ≤ W j r := by
    have hη₀ : 0 ≤ η r := mul_nonneg hρ (sub_nonneg.mpr hr.1)
    have hu (i : ℕ) : 0 ≤ U i r := (hJ₀ i r hr).trans (hJU i r hr)
    rcases hk with hk | hk
    · simpa only [W, χ, hk, Nat.reduceEqDiff, ite_false, pow_one, zero_mul, add_zero]
        using (mul_le_mul_of_nonneg_left (hJU (j + 1) r hr) hη₀).trans
          (le_add_of_nonneg_left (hu j))
    · simpa only [W, χ, hk, ite_true, one_mul] using
        (mul_le_mul_of_nonneg_left (hJU (j + 2) r hr) (sq_nonneg (η r))).trans
          (le_add_of_nonneg_left (add_nonneg (hu j) (mul_nonneg hη₀ (hu (j + 1)))))
  have hW₀ (j : ℕ) (r : ℝ) (hr : r ∈ Icc a c) : 0 ≤ W j r :=
    (mul_nonneg (pow_nonneg (mul_nonneg hρ (sub_nonneg.mpr hr.1)) k)
      (hJ₀ _ _ hr)).trans (hselect j r hr)
  change W 0 c + (∫ r in a..c, W 1 r) ≤ L at h
  have hc : c ∈ Icc a c := ⟨hac.le, le_rfl⟩
  constructor
  · have hpoint := hselect 0 c hc
    simp only [zero_add, η, mul_pow, mul_assoc] at hpoint ⊢
    exact hpoint.trans ((le_add_of_nonneg_right
      (intervalIntegral.integral_nonneg hac.le (hW₀ 1))).trans h)
  · have hi : ContinuousOn (fun r => η r ^ k * J (k + 1) r) (Icc a c) :=
      (hηc.pow k).continuousOn.mul (hJ _)
    have hd := intervalIntegral.integral_mono_on (μ := volume) hac.le
      (hi.intervalIntegrable_of_Icc hac.le) ((hWc 1).intervalIntegrable_of_Icc hac.le)
      (fun r hr => by simpa only [Nat.add_comm 1 k] using hselect 1 r hr)
    simp only [η, mul_pow, mul_assoc, intervalIntegral.integral_const_mul] at hd
    exact hd.trans ((le_add_of_nonneg_left (hW₀ 0 c hc)).trans h)

private theorem curvatureDifference_word_row_continuous
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {a b : ℝ} (hab : a < b) (x : Torus2)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → E}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc a b ×ˢ univ))
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Icc a b ×ˢ univ)) (j : ℕ) :
    let g := fun r y => torusHeatKernel (b - r) (x - y) *
      covariantWordEnergy act (B r) (u r) j y
    (∀ r ∈ Ico a b, Continuous (g r)) ∧
      ∀ c ∈ Ioo a b, ContinuousOn (fun r => ∫ y, g r y) (Icc a c) := by
  intro g
  let J r := covariantWordEnergy act (B r) (u r) j
  have hJ : Continuous (fun z : Icc a b × Torus2 => J z.1 z.2) :=
    backwardWord_continuous_list _ fun w _ =>
      ((continuous_torusLift_slab (f := fun r => covariantDerivativeWord act (B r) (u r) w)
        (contDiffOn_covariantDerivativeWord act hab hB hu w).continuousOn).norm.pow 2)
  constructor
  · intro r hr
    have hK := (continuous_torusHeatKernel (sub_pos.mpr hr.2)).comp
      (continuous_const.sub continuous_id : Continuous (fun y : Torus2 => x - y))
    exact hK.mul (hJ.comp (continuous_const (y := (⟨r, hr.1, hr.2.le⟩ : Icc a b))
      |>.prodMk continuous_id))
  · intro c hc
    have hK := continuous_torusLift_slab (f := fun r y => torusHeatKernel (b - r) (x - y))
      (lateHeatRow_backwardWeight (a := a) hc.2 x).1.continuousOn
    have hinc : Continuous (fun z : Icc a c × Torus2 =>
        (Set.inclusion (Icc_subset_Icc_right hc.2.le) z.1, z.2) : _ → Icc a b × Torus2) :=
      (continuous_inclusion _).prodMap continuous_id
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun r : Icc a c => ∫ y, g r y)
    simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
      (μ := (volume : Measure Torus2)) (s := univ) (f := fun (r : Icc a c) y => g r y)
      (hK.mul (hJ.comp hinc)) isCompact_univ

private theorem curvatureDifference_sqrt_le {X Y s : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hs : 0 ≤ s) :
    Real.sqrt (X + (s / (1 + s)) ^ 2 * Y) ≤ Real.sqrt X + (s / (1 + s)) * Real.sqrt Y := by
  have hscale : 0 ≤ s / (1 + s) := by positivity
  have h := mul_nonneg (Real.sqrt_nonneg X) (mul_nonneg hscale (Real.sqrt_nonneg Y))
  calc
    _ ≤ Real.sqrt ((Real.sqrt X + (s / (1 + s)) * Real.sqrt Y) ^ 2) := by
      apply Real.sqrt_le_sqrt
      rw [add_sq, mul_pow, Real.sq_sqrt hX, Real.sq_sqrt hY]
      linarith only [h]
    _ = _ := Real.sqrt_sq (by positivity)

/-- TeX L4492–4514 and L4633–4645. Apply zeroth-order coupled energy to
the difference and commute one or two words on the restarted slab, keeping a
curvature factor on the scalar initial slice. -/
theorem eventually_exists_flatHeatRow_curvatureDifference_wordEnergy_le
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) :
  (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
  (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
  ∀ᶠ C₀ : ℝ in atTop, ∀ k : ℕ, k = 1 ∨ k = 2 →
    ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℝ}, 0 ≤ a → a < b →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤} {p q : ℝ → Torus2 → OneFormVal E},
        IsYMFlowOn S (Icc a b) B →
        IsClassicalSolOn (fun r => covLapOneForm act (B r)) (Icc a b) p →
        IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc a b) q →
        ∀ x : Torus2,
          let F := fun r => curvature S (B r)
          let A := curvNorm S B F a b k
          let d := fun r y => q r y - p r y
          heatRowWordEnergy (oneFormAct act) B d a b x k ≤
            ENNReal.ofReal C * gronwallFactor C₀ F a b * (1 + A ^ (k - 1)) *
              ((1 + A) * heatRowSliceSq b x d a ^ (1 / 2 : ℝ) +
                A * heatRowSliceSq b x p a ^ (1 / 2 : ℝ)) := by
  intro hact hskew
  let M := differenceActionBound act
  have hM : 0 ≤ M := differenceActionBound_nonneg act
  filter_upwards [eventually_ge_atTop (M / 2)] with C₀ hC₀
  intro k hk
  let C := (2 : ℝ) ^ (k + 1) * 2 ^ k * Real.exp ((M ^ 2 + 4 * M) / 2)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro a b _ hab B p q hB hp hq x F A d
  obtain ⟨hA, f, hf, hf₀, hfF, hL, hfI, hfSq⟩ :=
    difference_curvature_profile S hab hB.1 k
  let L := ∫ r in a..b, f 0 r
  have hL₀ : 0 ≤ L := intervalIntegral.integral_nonneg hab.le fun r _ => hf₀ 0 r
  let K := fun r y => torusHeatKernel (b - r) (x - y)
  let act' := oneFormAct act
  let J := fun j r => ∫ y, K r y * covariantWordEnergy act' (B r) (d r) j y
  let P := fun j r => ∫ y, K r y * covariantWordEnergy act' (B r) (p r) j y
  let X := ∫ y, K a y * ‖d a y‖ ^ 2
  let Y := ∫ y, K a y * ‖p a y‖ ^ 2
  have hK₀ (r : ℝ) (hr : r < b) (y : Torus2) : 0 ≤ K r y :=
    (torusHeatKernel_pos (sub_pos.mpr hr) _).le
  have hX : 0 ≤ X := integral_nonneg fun y => mul_nonneg (hK₀ a hab y) (sq_nonneg _)
  have hY : 0 ≤ Y := integral_nonneg fun y => mul_nonneg (hK₀ a hab y) (sq_nonneg _)
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => d z.1 (torusProj z.2))
      (Icc a b ×ˢ univ) := hq.1.sub hp.1
  have hJc j := curvatureDifference_word_row_continuous act' hab x hB.1 hd j
  have hPc j := curvatureDifference_word_row_continuous act' hab x hB.1 hp.1 j
  have hJ₀ (j : ℕ) (r : ℝ) (hr : r < b) : 0 ≤ J j r :=
    integral_nonneg fun y => mul_nonneg (hK₀ r hr y) (covariantWordEnergy_nonneg _ _ _ _ _)
  have hP₀ (j : ℕ) (r : ℝ) (hr : r < b) : 0 ≤ P j r :=
    integral_nonneg fun y => mul_nonneg (hK₀ r hr y) (covariantWordEnergy_nonneg _ _ _ _ _)
  have hJ0 : J 0 a = X := by simp [J, X, covariantWordEnergy, covariantDerivativeWords,
    covariantDerivativeWord]
  have hP0 : P 0 a = Y := by simp [P, Y, covariantWordEnergy, covariantDerivativeWords,
    covariantDerivativeWord]
  let χ : ℝ := if k = 2 then 1 else 0
  have hχ : χ = 0 ∨ χ = 1 := by by_cases h : k = 2 <;> simp [χ, h]
  have hχ₀ : 0 ≤ χ := by
    rcases hχ with h | h
    · exact h.ge
    · exact h.symm ▸ zero_le_one
  have h₀ : L ≤ A.toReal := by simpa only [pow_zero, one_mul] using hfI 0 (Nat.zero_le k)
  have h₁ : (∫ r in a..b, Real.sqrt (r - a) * f 1 r) ≤ A.toReal := by
    have hk₁ : 1 ≤ k := by omega
    simpa only [pow_one] using hfI 1 hk₁
  have h₂ (h : χ = 1) : (∫ r in a..b, (r - a) * f 2 r) ≤ A.toReal := by
    have hk₂ : k = 2 := by by_contra hne; simp [χ, hne] at h
    refine le_trans ?_ (hfI 2 hk₂.ge)
    apply le_of_eq
    exact intervalIntegral.integral_congr fun r hr => by
      rw [uIcc_of_le hab.le] at hr
      rw [Real.sq_sqrt (sub_nonneg.mpr hr.1)]
  let budget := M * L + (M ^ 2 + 4 * M)
  let bound (s : ℝ) := (2 : ℝ) ^ (k + 1) * 2 ^ k * Real.exp (budget / 2) *
    (1 + s ^ (k - 1)) * ((1 + s) * Real.sqrt X + s * Real.sqrt Y)
  -- The rate budget is uniform over positive scales above the curvature size.
  have hbound (s : ℝ) (hs : 0 < s) (hAs : A.toReal ≤ s) :
      heatRowWordEnergy act' B d a b x k ≤ ENNReal.ofReal (bound s) := by
    let scl := s / (1 + s)
    let σ := (2 * (1 + s))⁻¹
    let ρ := σ ^ 2
    let H := M / scl
    let η := fun r => ρ * (r - a)
    let R := fun r => H * f 0 r + H ^ 2 * η r * f 0 r ^ 2 +
      2 * H * Real.sqrt (η r) * f 1 r + H * χ * η r * f 2 r
    have hscl : 0 < scl := by dsimp only [scl]; positivity
    have hscl₁ : scl ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hσ : 0 < σ := by dsimp only [σ]; positivity
    have hρ : 0 < ρ := sq_pos_of_pos hσ
    have hρ₁ : ρ ≤ 1 / 4 := by
      have hσ₁ : σ ≤ 1 / 2 := by
        rw [div_eq_mul_inv, one_mul]
        change (2 * (1 + s))⁻¹ ≤ 2⁻¹
        exact (inv_le_inv₀ (by positivity) (by norm_num)).mpr (by linarith)
      calc ρ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hσ.le hσ₁ 2
           _ = 1 / 4 := by norm_num
    have hH : 0 ≤ H := div_nonneg hM hscl.le
    have hRc : Continuous R := by dsimp only [R, η]; fun_prop
    have hR₀ (r : ℝ) (hr : r ∈ Icc a b) : 0 ≤ R r := by
      have hη : 0 ≤ η r := mul_nonneg hρ.le (sub_nonneg.mpr hr.1)
      have h₀ := hf₀ 0 r
      have h₁ := hf₀ 1 r
      have h₂ := hf₀ 2 r
      dsimp only [R]
      positivity
    have hbudget : (∫ r in a..b, R r) ≤ budget :=
      difference_rate_budget hab hM hs hAs f hf hχ h₀ h₁ h₂ hfSq
    let Z := σ⁻¹ ^ k * Real.exp (budget / 2) * Real.sqrt (X + scl ^ 2 * Y)
    have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
    have hZsq : ρ ^ k * Z ^ 2 = Real.exp budget * (X + scl ^ 2 * Y) := by
      dsimp only [Z, ρ]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
      norm_num only [Nat.cast_ofNat]
      rw [show 2 * (budget / 2) = budget by ring, pow_right_comm σ⁻¹ k 2,
        ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, mul_inv_cancel₀ hσ.ne']
      ring
    have hcut (c : ℝ) (hc : c ∈ Ioo a b) :
        (c - a) ^ k * J k c ≤ Z ^ 2 ∧
          (∫ r in a..c, (r - a) ^ k * J (k + 1) r) ≤ Z ^ 2 := by
      have hsub : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hc.2.le
      have hsub' : Icc a c ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Icc a b ×ˢ univ :=
        prod_mono hsub Subset.rfl
      have hp' : IsClassicalSolOn (fun r => covLapOneForm act (B r)) (Icc a c) p :=
        ⟨hp.1.mono hsub', fun r hr => hp.2 r (interior_mono hsub hr)⟩
      have hq' : IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc a c) q :=
        ⟨hq.1.mono hsub', fun r hr => hq.2 r (interior_mono hsub hr)⟩
      let U := fun j r => ∫ y, K r y * (covariantWordEnergy act' (B r) (d r) j y +
        scl ^ 2 * covariantWordEnergy act' (B r) (p r) j y)
      have hU (j : ℕ) (r : ℝ) (hr : r ∈ Icc a c) : U j r = J j r + scl ^ 2 * P j r := by
        have hr' : r ∈ Ico a b := ⟨hr.1, hr.2.trans_lt hc.2⟩
        have hJr := ((hJc j).1 r hr').integrable_of_hasCompactSupport
          (μ := (volume : Measure Torus2)) (.of_compactSpace _)
        have hPr := (((hPc j).1 r hr').const_mul (scl ^ 2)).integrable_of_hasCompactSupport
          (μ := (volume : Measure Torus2)) (.of_compactSpace _)
        dsimp only [U, J, P]
        simp_rw [mul_add, mul_left_comm (K r _) (scl ^ 2)]
        rw [integral_add hJr hPr, integral_const_mul]
      have h := difference_coupled_cutoff S act hact hskew hc.1 hc.2 x
        ⟨hB.1.mono hsub', fun r hr => hB.2 r (interior_mono hsub hr)⟩ hp' hq'
        hscl hscl₁ hχ hρ.le hρ₁ f (fun i => (hf i).continuousOn) hf₀
        (fun i r hr => hfF i r (hsub hr))
      change U 0 c + η c * U 1 c + χ * η c ^ 2 * U 2 c +
        (∫ r in a..c, U 1 r + η r * U 2 r + χ * η r ^ 2 * U 3 r) ≤
        Real.exp (∫ r in a..c, R r) * U 0 a at h
      have hInt : (∫ r in a..c, R r) ≤ budget :=
        (difference_prefix_le_internal hc.1.le hc.2.le hRc.continuousOn hR₀).trans hbudget
      rw [hU 0 a ⟨le_rfl, hc.1.le⟩, hJ0, hP0] at h
      have h := h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hInt)
        (show 0 ≤ X + scl ^ 2 * Y by positivity))
      let W (j : ℕ) (r : ℝ) := J j r + scl ^ 2 * P j r
      have hIU : (∫ r in a..c, U 1 r + η r * U 2 r + χ * η r ^ 2 * U 3 r) =
          ∫ r in a..c, W 1 r + η r * W 2 r + χ * η r ^ 2 * W 3 r := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le hc.1.le] at hr
        dsimp only
        rw [hU 1 r hr, hU 2 r hr, hU 3 r hr]
      rw [hU 0 c ⟨hc.1.le, le_rfl⟩, hU 1 c ⟨hc.1.le, le_rfl⟩, hU 2 c ⟨hc.1.le, le_rfl⟩,
        hIU, ← hZsq] at h
      obtain ⟨he, hi⟩ := curvatureDifference_cutoff_rows_le (scl := scl) hc.1 hρ.le hk J P
        (fun j => (hJc j).2 c hc) (fun j => (hPc j).2 c hc)
        (fun j r hr => hJ₀ j r (hr.2.trans_lt hc.2))
        (fun j r hr => hP₀ j r (hr.2.trans_lt hc.2)) h
      exact ⟨le_of_mul_le_mul_left he (pow_pos hρ k), le_of_mul_le_mul_left hi (pow_pos hρ k)⟩
    refine (difference_word_energy_cutoffs act' hab x k hB.1 hd hZ
      (fun r hr => (hcut r hr).1) (fun c hc => (hcut c hc).2)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hσinv : σ⁻¹ = 2 * (1 + s) := inv_inv _
    have hpower : (1 + s) ^ k ≤ (1 + s ^ (k - 1)) * (1 + s) := by
      rcases hk with hk | hk <;> rw [hk] <;> norm_num <;> nlinarith
    have hscaled : (1 + s) * (Real.sqrt X + scl * Real.sqrt Y) =
        (1 + s) * Real.sqrt X + s * Real.sqrt Y := by
      dsimp only [scl]
      field_simp
    calc
      _ ≤ (2 : ℝ) ^ (k + 1) * (2 * (1 + s)) ^ k * Real.exp (budget / 2) *
          (Real.sqrt X + scl * Real.sqrt Y) := by
        dsimp only [Z]
        rw [hσinv, ← mul_assoc, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (curvatureDifference_sqrt_le hX hY hs.le) (by positivity)
      _ ≤ bound s := by
        rw [mul_pow]
        calc
          _ ≤ (2 : ℝ) ^ (k + 1) * (2 ^ k * ((1 + s ^ (k - 1)) * (1 + s))) *
              Real.exp (budget / 2) * (Real.sqrt X + scl * Real.sqrt Y) := by gcongr
          _ = _ := by dsimp only [bound]; rw [← hscaled]; ring
  -- Approach the curvature size from above, also when it is zero.
  have hbnd : heatRowWordEnergy act' B d a b x k ≤ ENNReal.ofReal (bound A.toReal) := by
    have hc : Continuous bound := by dsimp only [bound]; fun_prop
    refine ge_of_tendsto ((ENNReal.continuous_ofReal.comp hc).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi A.toReal))) ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ∈ Ioi A.toReal)
    exact hbound s (ENNReal.toReal_nonneg.trans_lt hs) hs.le
  refine hbnd.trans ?_
  have hGr : gronwallFactor C₀ F a b = ENNReal.ofReal (Real.exp (C₀ * L)) := by
    rw [gronwallFactor, ← hL, ennrealExpMul_of_ne_top _ ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hL₀]
  have hAeq : A = ENNReal.ofReal A.toReal := (ENNReal.ofReal_toReal hA).symm
  have hXeq : heatRowSliceSq b x d a = ENNReal.ofReal X := difference_slice_eq_internal hab x d
    ((continuous_torusLift_slab (f := d) hd.continuousOn).comp
      (continuous_const (y := (⟨a, le_rfl, hab.le⟩ : Icc a b)) |>.prodMk continuous_id))
  have hYeq : heatRowSliceSq b x p a = ENNReal.ofReal Y := difference_slice_eq_internal hab x p
    ((continuous_torusLift_slab (f := p) hp.1.continuousOn).comp
      (continuous_const (y := (⟨a, le_rfl, hab.le⟩ : Icc a b)) |>.prodMk continuous_id))
  conv_rhs => rw [hGr, hXeq, hYeq, hAeq]
  rw [ENNReal.ofReal_rpow_of_nonneg hX (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg hY (by norm_num), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have hA₀ : 0 ≤ A.toReal := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_pow hA₀, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (pow_nonneg hA₀ _),
    ← ENNReal.ofReal_add zero_le_one hA₀]
  simp_rw [← ENNReal.ofReal_mul (show 0 ≤ 1 + A.toReal by positivity),
    ← ENNReal.ofReal_mul hA₀, ← ENNReal.ofReal_add
      (show 0 ≤ (1 + A.toReal) * Real.sqrt X by positivity)
      (mul_nonneg hA₀ (Real.sqrt_nonneg Y))]
  rw [← ENNReal.ofReal_mul hC.le,
    ← ENNReal.ofReal_mul (show 0 ≤ C * Real.exp (C₀ * L) by positivity),
    ← ENNReal.ofReal_mul (show 0 ≤ C * Real.exp (C₀ * L) * (1 + A.toReal ^ (k - 1))
      by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hexp : Real.exp (budget / 2) ≤ Real.exp ((M ^ 2 + 4 * M) / 2) * Real.exp (C₀ * L) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp only [budget]
    linarith only [mul_le_mul_of_nonneg_right hC₀ hL₀]
  dsimp only [bound, C]
  rw [mul_assoc ((2 : ℝ) ^ (k + 1) * 2 ^ k) (Real.exp _) (Real.exp _)]
  gcongr

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
private theorem terminalDifference_word_endpoint
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {a b : ℝ} (hab : a < b) (x : Torus2)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → E}
    (w : List (Fin 2))
    (hu : Continuous (fun p : Icc a b × Torus2 =>
      covariantDerivativeWord act (B p.1) (u p.1) w p.2)) :
    ENNReal.ofReal (Real.sqrt (b - a) ^ w.length *
      ‖covariantDerivativeWord act (B b) (u b) w x‖) ≤
      heatRowWordEnergy act B u a b x w.length := by
  let v (r : ℝ) := covariantDerivativeWord act (B r) (u r) w
  let f (r : ℝ) := (ENNReal.ofReal ((r - a) ^ w.length) * heatRowSliceSq b x v r) ^ (1 / 2 : ℝ)
  let M := essSup f (volume.restrict (Ioo a b))
  have hM : M ≤ heatRowWordEnergy act B u a b x w.length := by
    unfold heatRowWordEnergy
    exact le_add_right le_rfl |>.trans (List.single_le_sum
      (fun z _ => zero_le (a := z)) _ (List.mem_map_of_mem
        (mem_covariantDerivativeWords_iff.mpr rfl)))
  refine le_trans ?_ hM
  let e (r : ℝ) := (r - a) ^ w.length * ∫ y, torusHeatKernel (b - r) (x - y) * ‖v r y‖ ^ 2
  have hlim : Tendsto (fun r => ENNReal.ofReal (Real.sqrt (e r))) (𝓝[<] b)
      (𝓝 (ENNReal.ofReal (Real.sqrt (b - a) ^ w.length * ‖v b x‖))) := by
    have he : Tendsto e (𝓝[<] b) (𝓝 ((b - a) ^ w.length * ‖v b x‖ ^ 2)) :=
      (((continuous_sub_right a).pow w.length).continuousAt.continuousWithinAt.tendsto).mul
        (tendsto_flatHeatRow_sqNorm_moving_slice_internal hab hu x)
    have hroot : Tendsto (fun r => ENNReal.ofReal (Real.sqrt (e r))) (𝓝[<] b)
        (𝓝 (ENNReal.ofReal (Real.sqrt ((b - a) ^ w.length * ‖v b x‖ ^ 2)))) :=
      (ENNReal.continuous_ofReal.comp Real.continuous_sqrt).continuousAt.tendsto.comp he
    have hpow : Real.sqrt ((b - a) ^ w.length) = Real.sqrt (b - a) ^ w.length := by
      simp only [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (sub_nonneg.mpr hab.le)]
      rw [mul_comm]
    simpa only [Real.sqrt_mul (pow_nonneg (sub_nonneg.mpr hab.le) _),
      hpow, Real.sqrt_sq (norm_nonneg _)] using hroot
  have hf (r : ℝ) (hr : r ∈ Ioo a b) : ENNReal.ofReal (Real.sqrt (e r)) = f r := by
    have h₁ : 0 ≤ (r - a) ^ w.length := pow_nonneg (sub_nonneg.mpr hr.1.le) _
    have h₂ : 0 ≤ e r := mul_nonneg h₁ (integral_nonneg fun y =>
      mul_nonneg (torusHeatKernel_pos (sub_pos.mpr hr.2) _).le (sq_nonneg _))
    have hvc : Continuous (v r) := hu.comp
      (continuous_const (y := (⟨r, hr.1.le, hr.2.le⟩ : Icc a b)) |>.prodMk continuous_id)
    dsimp only [f]
    rw [difference_slice_eq_internal hr.2 x v hvc, ← ENNReal.ofReal_mul h₁]
    change ENNReal.ofReal (Real.sqrt (e r)) = ENNReal.ofReal (e r) ^ (1 / 2 : ℝ)
    rw [ENNReal.ofReal_rpow_of_nonneg h₂ (by norm_num), Real.sqrt_eq_rpow]
  by_contra! hlt
  obtain ⟨c, hcb, hc⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hlim (Ioi_mem_nhds hlt))
  have hae : ∀ᵐ r ∂volume.restrict (Ioo a b), f r ≤ M := ENNReal.ae_le_essSup f
  have hsub : Ioo (max a c) b ⊆ Ioo a b := Ioo_subset_Ioo_left (le_max_left _ _)
  have hzero : volume.restrict (Ioo a b) (Ioo (max a c) b) = 0 := by
    refine measure_mono_null (fun r hr => not_le.mpr ?_) (ae_iff.mp hae)
    rw [← hf r (hsub hr)]
    exact hc (Ioo_subset_Ioo_left (le_max_right a c) hr)
  rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub, Real.volume_Ioo,
    ENNReal.ofReal_eq_zero] at hzero
  exact (not_le_of_gt (sub_pos.mpr (max_lt hab hcb))) hzero

private theorem terminalDifference_scalar_form_column
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {s a b T : ℝ} (hs : 0 < s) (hsa : s < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a T ×ˢ univ))
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsCovHeatKernel act T B p) (y : Torus2) (v : OneFormVal E) :
    IsClassicalSolOn (fun r => covLapOneForm act (B r)) (Icc a b)
      (fun r z => oneFormHeatKernel (p s y r z) v) := by
  have h (i : Fin 2) :=
    isClassicalSolOn_isCovHeatKernel_column act hskew hs hsa hab hb hB hp y (v i)
  refine ⟨?_, ?_⟩
  · apply contDiffOn_piLp'
    intro i
    exact (h i).1
  intro r hr z
  let P := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => E)).symm.toContinuousLinearMap
  have hd : HasDerivAt (fun r i => p s y r z (v i))
      (fun i => covLap act (B r) (fun z => p s y r z (v i)) z) r :=
    hasDerivAt_pi.mpr fun i => (h i).2 r hr z
  exact P.hasFDerivAt.comp_hasDerivAt r hd

private theorem terminalDifference_potential_integral_le
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {s a : ℝ} (hsa : s ≤ a) :
    ENNReal.ofReal (∫ r in s..a, curvatureKernelPotentialSup S act B r) ≤
      ENNReal.ofReal (2 * ‖act.toContinuousBilinearMap‖) *
        twoFormL1LinfNorm (fun r => curvature S (B r)) s a := by
  let K := 2 * ‖act.toContinuousBilinearMap‖
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hP (r : ℝ) : 0 ≤ curvatureKernelPotentialSup S act B r :=
    Real.iSup_nonneg fun z : Torus2 => ContinuousLinearMap.opNorm_nonneg
      (curvatureHeatPotential S act (B r) z)
  refine (ofReal_intervalIntegral_le_lintegral hsa
    (fun r _ => hP r)).trans ?_
  rw [twoFormL1LinfNorm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun r =>
    (ofReal_iSup_le_iSup_ofReal (fun z : Torus2 => ‖curvatureHeatPotential S act (B r) z‖)).trans ?_
  rw [ENNReal.mul_iSup]
  refine iSup_mono fun z => ?_
  rw [twoFormNorm_curvature_eq_norm, ← ENNReal.ofReal_mul hK]
  exact ENNReal.ofReal_le_ofReal (norm_curvatureHeatPotential_le_component S act (B r) z)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem terminalDifference_sqrt_row_eq {a t : ℝ} (hat : a < t) (x : Torus2)
    (u : ℝ → Torus2 → E) (hu : Continuous (u a)) :
    heatRowSliceSq t x u a ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (Real.sqrt (∫ z, torusHeatKernel (t - a) (x - z) * ‖u a z‖ ^ 2)) := by
  have h₀ : 0 ≤ ∫ z, torusHeatKernel (t - a) (x - z) * ‖u a z‖ ^ 2 :=
    integral_nonneg fun z => mul_nonneg (torusHeatKernel_pos (sub_pos.mpr hat) _).le (sq_nonneg _)
  rw [difference_slice_eq_internal hat x u hu, ENNReal.ofReal_rpow_of_nonneg h₀ (by norm_num),
    ← Real.sqrt_eq_rpow]

/-- TeX L4350–4359 and L4607–4647. Restart at the midpoint, control the
initial difference by the signed zeroth-order comparison, and combine the
two Gaussian factors in the weighted terminal estimate. -/
theorem exists_eventually_norm_terminal_curvatureKernelDifference_word_le_gaussian
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) :
  (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
  (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ C₀ : ℝ in atTop, ∀ k : ℕ, k = 1 ∨ k = 2 →
    ∃ C : ℝ, 0 < C ∧ ∀ {s t T : ℝ}, 0 < s → s < t → t ≤ T → t - s ≤ 1 →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
        IsCovHeatKernelCurv S act T B q →
        ∀ (y x : Torus2) (w : List (Fin 2)), w.length = k →
          let F := fun r => curvature S (B r)
          let A := curvNorm S B F s t k
          let d := fun z => q s y t z - oneFormHeatKernel (p s y t z)
          ENNReal.ofReal ‖covariantDerivativeKernelWord (oneFormAct act) (B t) d w x‖ ≤
            ENNReal.ofReal C * gronwallFactor C₀ F s t * A * (1 + A ^ (k - 1)) *
              ENNReal.ofReal (Real.exp (-(c * dist x y ^ 2 / (t - s))) /
                Real.sqrt (t - s) ^ (k + 2)) := by
  intro hact hskew
  obtain ⟨H, hH, hmid⟩ := exists_backwardWord_midpoint_datum (E := OneFormVal E)
  let K := 2 * ‖act.toContinuousBilinearMap‖
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨1 / 32, by norm_num, ?_⟩
  filter_upwards [eventually_exists_flatHeatRow_curvatureDifference_wordEnergy_le S act hact hskew,
    eventually_ge_atTop K] with C₀ henergy hC₀
  intro k hk
  obtain ⟨C, hC, henergy⟩ := henergy k hk
  refine ⟨C * (K + 3) * (H * Real.sqrt 2 ^ k), by positivity, ?_⟩
  intro s t T hs hst ht hlag B hB p hp q hq y x w hw F A d
  let τ := t - s
  let a := (s + t) / 2
  have hτ : 0 < τ := sub_pos.mpr hst
  have hsa : s < a := by dsimp only [a]; linarith
  have hat : a < t := by dsimp only [a]; linarith
  have haLag : a - s = τ / 2 := by dsimp only [a, τ]; ring
  have htLag : t - a = τ / 2 := by dsimp only [a, τ]; ring
  have hKsymm (z : Torus2) :
      torusHeatKernel (a - s) (y - z) = torusHeatKernel (a - s) (z - y) := by
    rw [← neg_sub z y, torusHeatKernel_neg (sub_pos.mpr hsa)]
  have hBa : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc a T ×ˢ univ) :=
    hB.1.mono (prod_mono (fun _ hr => ⟨(hs.trans hsa).trans_le hr.1, hr.2⟩) Subset.rfl)
  have hsub : Icc a t ⊆ Ioc 0 T :=
    fun _ hr => ⟨(hs.trans hsa).trans_le hr.1, hr.2.trans ht⟩
  have hBt : IsYMFlowOn S (Icc a t) B :=
    ⟨hB.1.mono (prod_mono hsub Subset.rfl), fun r hr => hB.2 r (interior_mono hsub hr)⟩
  have hscalar (z : Torus2) : ‖oneFormHeatKernel (p s y a z)‖ ≤
      torusHeatKernel (a - s) (z - y) :=
    (norm_oneFormHeatKernel_le _).trans (norm_isCovHeatKernel_le_torusHeatKernel_of_skew
      act hskew hp hs hsa (hat.le.trans ht) (fun r hr =>
        contDiff_torusLift_slice (hB.1.of_le (by simp))
          ⟨hs.trans hr.1, hr.2.le.trans (hat.le.trans ht)⟩) y z)
  let I := ∫ r in s..a, curvatureKernelPotentialSup S act B r
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg hsa.le
    (fun r _ => Real.iSup_nonneg fun z : Torus2 => ContinuousLinearMap.opNorm_nonneg
      (curvatureHeatPotential S act (B r) z))
  let J := ENNReal.ofReal (min I 2)
  let P := ENNReal.ofReal (Real.exp I)
  have hP : 1 ≤ P := ENNReal.one_le_ofReal.mpr (Real.one_le_exp hI)
  have hJ : J ≤ ENNReal.ofReal K * A :=
    (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans
      ((terminalDifference_potential_integral_le S act B hsa.le).trans
        (mul_le_mul_right ((twoFormL1LinfNorm_mono (G := F) le_rfl hat.le).trans
          (twoFormL1LinfNorm_le_curvNorm S B F s t k)) _))
  have hJ₂ : J ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (min_le_right _ _)
  have hGr : gronwallFactor C₀ F a t * P ≤ gronwallFactor C₀ F s t := by
    have hi := ofReal_exp_curvatureHeatPotential_act_le_gronwallFactor S act B
      (c := 1) zero_le_one hsa.le
    have hPi : P ≤ gronwallFactor C₀ F s a := by
      simp only [one_mul] at hi
      exact hi.trans (gronwallFactor_mono_const hC₀ F s a)
    rw [mul_comm, ← gronwallFactor_mul_split C₀ F hsa.le hat.le]
    exact mul_le_mul_left hPi _
  -- Use the signed estimate for small potential and domination of both kernels for large potential.
  have hdiff (z : Torus2) : ‖q s y a z - oneFormHeatKernel (p s y a z)‖ ≤
      torusHeatKernel (a - s) (z - y) * (min I 2 * Real.exp I) := by
    have h₁ := norm_isCovHeatKernelCurv_sub_oneFormHeatKernel_le S act hskew hs hsa
      (hat.le.trans ht) hB hp hq y z
    have h₂ := norm_isCovHeatKernelCurv_le_torusHeatKernel S act hskew (hB.1.of_le (by simp))
      hq hs hsa (hat.le.trans ht) y z
    let L := torusHeatKernel (a - s) (z - y)
    have hL : 0 ≤ L := (torusHeatKernel_pos (sub_pos.mpr hsa) _).le
    change ‖q s y a z - oneFormHeatKernel (p s y a z)‖ ≤ I * Real.exp I * L at h₁
    change ‖q s y a z‖ ≤ Real.exp I * L at h₂
    rcases le_total I 2 with hi | hi
    · rw [min_eq_left hi]
      simpa only [L, mul_comm L] using h₁
    · rw [min_eq_right hi]
      calc
        _ ≤ ‖q s y a z‖ + ‖oneFormHeatKernel (p s y a z)‖ :=
          norm_sub_le (q s y a z) (oneFormHeatKernel (p s y a z))
        _ ≤ Real.exp I * L + L := add_le_add h₂ (hscalar z)
        _ ≤ L * (2 * Real.exp I) := by
          linarith only [mul_le_mul_of_nonneg_right (Real.one_le_exp hI) hL]
  have hAL : ContDiff ℝ (⊤ : ℕ∞) (B t ∘ torusProj) :=
    contDiff_torusLift_slice (f := B) hBt.1 ⟨hat.le, le_rfl⟩
  have hdL : ContDiff ℝ (⊤ : ℕ∞) (d ∘ torusProj) := by
    obtain ⟨η, rfl⟩ := torusProj_surjective y
    have hmap : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : Fin 2 → ℝ => (s, η, t, ξ)) :=
      contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
    have hqL : ContDiff ℝ (⊤ : ℕ∞) (fun ξ => q s (torusProj η) t (torusProj ξ)) :=
      hq.1.comp_contDiff hmap (fun _ => ⟨hs, hst, ht⟩)
    have hpL : ContDiff ℝ (⊤ : ℕ∞) (fun ξ => p s (torusProj η) t (torusProj ξ)) :=
      hp.1.comp_contDiff hmap (fun _ => ⟨hs, hst, ht⟩)
    let L : (E →L[ℝ] E) →L[ℝ] OneFormVal E →L[ℝ] OneFormVal E := oneFormHeatKernel
    have hL : ContDiff ℝ (⊤ : ℕ∞) L :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := (⊤ : ℕ∞))
        (E := E →L[ℝ] E) (F := OneFormVal E →L[ℝ] OneFormVal E) L
    exact hqL.sub (hL.comp hpL)
  let M := covariantDerivativeKernelWord (oneFormAct act) (B t) d w x
  let g := Real.exp (-((1 / 32 : ℝ) * dist x y ^ 2 / τ))
  let R := ENNReal.ofReal (C * (K + 3) * (H * Real.sqrt 2 ^ k)) *
    gronwallFactor C₀ F s t * A * (1 + A ^ (k - 1)) *
      ENNReal.ofReal (g / Real.sqrt τ ^ (k + 2))
  change ENNReal.ofReal ‖M‖ ≤ R
  have hcolumn (v : OneFormVal E) : ENNReal.ofReal ‖M v‖ ≤ R * ENNReal.ofReal ‖v‖ := by
    let u (r : ℝ) (z : Torus2) := oneFormHeatKernel (p s y r z) v
    let u' (r : ℝ) (z : Torus2) := q s y r z v
    let Δ (r : ℝ) (z : Torus2) := u' r z - u r z
    have hu := terminalDifference_scalar_form_column act hskew hs hsa hat ht hBa hp y v
    have hu' := isClassicalSolOn_isCovHeatKernelCurv_column S act hskew hs hsa hat ht hBa hq y v
    have hΔ : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => Δ z.1 (torusProj z.2))
        (Icc a t ×ˢ univ) := hu'.1.sub hu.1
    have hu₀ : Continuous (u a) := (continuous_torusLift_slab (f := u) hu.1.continuousOn).comp
      (continuous_const (y := (⟨a, le_rfl, hat.le⟩ : Icc a t)) |>.prodMk continuous_id)
    have hΔ₀ : Continuous (Δ a) := (continuous_torusLift_slab (f := Δ) hΔ.continuousOn).comp
      (continuous_const (y := (⟨a, le_rfl, hat.le⟩ : Icc a t)) |>.prodMk continuous_id)
    let D := ENNReal.ofReal (H / τ * g)
    let U := ENNReal.ofReal ‖v‖
    have huRow : heatRowSliceSq t x u a ^ (1 / 2 : ℝ) ≤ D * U := by
      rw [terminalDifference_sqrt_row_eq hat x u hu₀, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [htLag]
      have h := hmid hτ hlag y x (norm_nonneg v) hu₀ (fun z => by
        rw [← haLag, hKsymm]
        exact ((oneFormHeatKernel (p s y a z)).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hscalar z) (norm_nonneg v)))
      simpa only [g, dist_comm y x] using h
    have hΔRow : heatRowSliceSq t x Δ a ^ (1 / 2 : ℝ) ≤ D * (J * P) * U := by
      have hmin : 0 ≤ min I 2 := le_min hI zero_le_two
      rw [terminalDifference_sqrt_row_eq hat x Δ hΔ₀,
        ← ENNReal.ofReal_mul hmin, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [htLag, mul_assoc]
      have h := hmid hτ hlag y x (M := min I 2 * Real.exp I * ‖v‖)
        (mul_nonneg (mul_nonneg hmin (Real.exp_nonneg _)) (norm_nonneg v))
        hΔ₀ (fun z => by
          rw [← haLag, hKsymm]
          change ‖(q s y a z - oneFormHeatKernel (p s y a z)) v‖ ≤ _
          rw [← mul_assoc]
          exact ((q s y a z - oneFormHeatKernel (p s y a z)).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right (hdiff z) (norm_nonneg v)))
      simpa only [g, dist_comm y x] using h
    let A' := curvNorm S B F a t k
    have hA' : A' ≤ A := curvNorm_mono_interval S B F hsa.le le_rfl k
    have hpoly : 1 + A' ^ (k - 1) ≤ 1 + A ^ (k - 1) :=
      add_le_add_right (pow_le_pow_left' hA' _) _
    have hsmall : (1 + A') * J ≤ ENNReal.ofReal (K + 2) * A := by
      rw [ENNReal.ofReal_add hK zero_le_two, add_mul, add_mul, one_mul]
      exact add_le_add hJ (mul_le_mul' hA' hJ₂ |>.trans_eq (mul_comm _ _))
    have hrow :
        (1 + A') * heatRowSliceSq t x Δ a ^ (1 / 2 : ℝ) +
          A' * heatRowSliceSq t x u a ^ (1 / 2 : ℝ) ≤
          (ENNReal.ofReal (K + 3) * A) * P * D * U := by
      calc
        _ ≤ (1 + A') * (D * (J * P) * U) + A' * (D * U) :=
          add_le_add (mul_le_mul_right hΔRow _) (mul_le_mul_right huRow _)
        _ = (((1 + A') * J) * P + A') * (D * U) := by
          rw [add_mul (((1 + A') * J) * P) A' (D * U)]
          congr 1
          ac_rfl
        _ ≤ (ENNReal.ofReal (K + 2) * A * P + A * P) * (D * U) := by
          exact mul_le_mul_left
            (add_le_add (mul_le_mul_left hsmall P) (hA'.trans (le_mul_of_one_le_right' hP))) _
        _ = _ := by
          have hsum : ENNReal.ofReal (K + 3) = ENNReal.ofReal (K + 2) + 1 := by
            rw [show K + 3 = (K + 2) + 1 by ring, ENNReal.ofReal_add (by positivity) zero_le_one,
              ENNReal.ofReal_one]
          simp only [hsum, add_mul, one_mul]
          ac_rfl
    have hend := terminalDifference_word_endpoint (oneFormAct act) hat x (B := B) (u := Δ) w
      (continuous_torusLift_slab (f := fun r =>
        covariantDerivativeWord (oneFormAct act) (B r) (Δ r) w)
        (contDiffOn_covariantDerivativeWord (oneFormAct act) hat hBt.1 hΔ w).continuousOn)
    have heq : (fun z => d z v) = Δ t := by
      funext z
      exact sub_apply (q s y t z) (oneFormHeatKernel (p s y t z)) v
    rw [← heq, ← covariantDerivativeKernelWord_apply_of_contDiff _ hAL hdL, hw] at hend
    let L := Real.sqrt (t - a) ^ k
    have hL : 0 < L := pow_pos (Real.sqrt_pos.2 (sub_pos.mpr hat)) _
    have hweighted : ENNReal.ofReal (L * ‖M v‖) ≤
        (ENNReal.ofReal (C * (K + 3)) * gronwallFactor C₀ F s t *
          A * (1 + A ^ (k - 1))) * D * U := by
      have he := henergy (hs.trans hsa).le hat hBt hu hu' x
      change heatRowWordEnergy (oneFormAct act) B Δ a t x k ≤
        ENNReal.ofReal C * gronwallFactor C₀ F a t * (1 + A' ^ (k - 1)) *
          ((1 + A') * heatRowSliceSq t x Δ a ^ (1 / 2 : ℝ) +
            A' * heatRowSliceSq t x u a ^ (1 / 2 : ℝ)) at he
      calc
        _ ≤ _ := hend.trans he
        _ ≤ ENNReal.ofReal C * gronwallFactor C₀ F a t * (1 + A ^ (k - 1)) *
            ((ENNReal.ofReal (K + 3) * A) * P * D * U) :=
          mul_le_mul' (mul_le_mul_right hpoly _) hrow
        _ = ENNReal.ofReal C * ENNReal.ofReal (K + 3) * (gronwallFactor C₀ F a t * P) *
            A * (1 + A ^ (k - 1)) * D * U := by ac_rfl
        _ ≤ _ := by
          rw [ENNReal.ofReal_mul hC.le]
          gcongr
    have hscale : L⁻¹ * (H / τ * g) =
        (H * Real.sqrt 2 ^ k) * (g / Real.sqrt τ ^ (k + 2)) := by
      dsimp only [L]
      rw [htLag, Real.sqrt_div hτ.le, div_pow, pow_add, Real.sq_sqrt hτ.le]
      field_simp [hτ.ne', (Real.sqrt_pos.2 hτ).ne',
        (show Real.sqrt (2 : ℝ) ≠ 0 by positivity)]
    have hcancel : ENNReal.ofReal L⁻¹ * ENNReal.ofReal L = 1 := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hL.le), inv_mul_cancel₀ hL.ne', ENNReal.ofReal_one]
    calc
      _ = ENNReal.ofReal L⁻¹ * ENNReal.ofReal (L * ‖M v‖) := by
        rw [ENNReal.ofReal_mul hL.le, ← mul_assoc, hcancel, one_mul]
      _ ≤ ENNReal.ofReal L⁻¹ *
          ((ENNReal.ofReal (C * (K + 3)) * gronwallFactor C₀ F s t *
            A * (1 + A ^ (k - 1))) * D * U) := mul_le_mul_right hweighted _
      _ = _ := by
        have hD : ENNReal.ofReal L⁻¹ * D =
            ENNReal.ofReal (H * Real.sqrt 2 ^ k) * ENNReal.ofReal (g / Real.sqrt τ ^ (k + 2)) := by
          rw [show D = ENNReal.ofReal (H / τ * g) from rfl,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hL.le), hscale, ENNReal.ofReal_mul (by positivity)]
        calc
          _ = (ENNReal.ofReal (C * (K + 3)) * gronwallFactor C₀ F s t *
              A * (1 + A ^ (k - 1))) * (ENNReal.ofReal L⁻¹ * D) * U := by ac_rfl
          _ = _ := by
            dsimp only [R]
            rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C * (K + 3)), hD]
            ac_rfl
  by_cases hR : R = ⊤
  · rw [hR]; exact le_top
  refine ENNReal.ofReal_le_of_le_toReal (ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg
    fun v => ?_)
  have h := (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top hR ENNReal.ofReal_ne_top)).mp
    (hcolumn v)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)] at h

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
private theorem terminalDifference_word_const_smul
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤)
    (c : ℝ) (u : Torus2 → E) (w : List (Fin 2)) :
    covariantDerivativeWord act A (fun z => c • u z) w =
      fun z => c • covariantDerivativeWord act A u w z := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    funext z
    simp only [covariantDerivativeWord, ih, covD, map_smul, smul_add, torusPartial,
      deriv_fun_const_smul_field]

private theorem terminalDifference_weightedTwoFormSup_transfer
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (F : ℝ → Torus2 → Fin 2 → Fin 2 → 𝔤) (w : List (Fin 2)) (c : ℝ)
    {b β r : ℝ} (hβ : 0 ≤ β) (hr : r ∈ Ioc 0 b) :
    weightedTwoFormSup S B F w c 0 r ≤ ENNReal.ofReal (b ^ β) *
      weightedTwoFormSup S B (fun r y i j => r ^ (-β) • F r y i j) w c 0 r := by
  have hpow : 1 ≤ b ^ β * r ^ (-β) := by
    rw [Real.rpow_neg hr.1.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hr.1 _),
      one_mul]
    exact Real.rpow_le_rpow hr.1.le hr.2 hβ
  have hscale (y : Torus2) :
      twoFormNorm (twoFormDerivativeWord S B
        (fun r y i j => r ^ (-β) • F r y i j) w r y) =
      r ^ (-β) * twoFormNorm (twoFormDerivativeWord S B F w r y) := by
    simp only [twoFormDerivativeWord, terminalDifference_word_const_smul, twoFormNorm,
      norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr.1.le _), mul_pow, ← Finset.mul_sum]
    rw [mul_left_comm (1 / 2 : ℝ), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (Real.rpow_nonneg hr.1.le _)]
  simp only [weightedTwoFormSup, hscale, ENNReal.ofReal_mul (Real.rpow_nonneg hr.1.le _),
    ← ENNReal.mul_iSup]
  rw [mul_left_comm (ENNReal.ofReal (b ^ β)), ← mul_assoc _ (ENNReal.ofReal (r ^ (-β))),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (hr.1.le.trans hr.2) _)]
  apply mul_le_mul_right
  simpa only [one_mul] using mul_le_mul_left (ENNReal.one_le_ofReal.mpr hpow)
    (⨆ y : Torus2, ENNReal.ofReal (twoFormNorm (twoFormDerivativeWord S B F w r y)))

private theorem terminalDifference_curvNorm_transfer
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (F : ℝ → Torus2 → Fin 2 → Fin 2 → 𝔤) {b β : ℝ} (hβ : 0 ≤ β)
    (k : ℕ) :
    curvNorm S B F 0 b k ≤ ENNReal.ofReal (b ^ β) *
      curvNorm S B (fun r y i j => r ^ (-β) • F r y i j) 0 b k := by
  let G (r : ℝ) (y : Torus2) (i j : Fin 2) := r ^ (-β) • F r y i j
  let L := ENNReal.ofReal (b ^ β)
  rw [curvNorm_eq_Ioc, curvNorm_eq_Ioc, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro w _
  change
    (∫⁻ r in Ioc 0 b, weightedTwoFormSup S B F w (((j : ℝ) + 1) / 2) 0 r ^ (2 : ℝ)) ^
        (1 / 2 : ℝ) +
      (∫⁻ r in Ioc 0 b, weightedTwoFormSup S B F w ((j : ℝ) / 2) 0 r) ≤
    L * ((∫⁻ r in Ioc 0 b, weightedTwoFormSup S B G w (((j : ℝ) + 1) / 2) 0 r ^ (2 : ℝ)) ^
        (1 / 2 : ℝ) +
      ∫⁻ r in Ioc 0 b, weightedTwoFormSup S B G w ((j : ℝ) / 2) 0 r)
  rw [mul_add]
  refine add_le_add ?_ ?_
  · have hL : (L ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = L := by rw [← ENNReal.rpow_mul]; norm_num
    have hLfin : L ^ (2 : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
    rw [← hL, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← lintegral_const_mul' _ _ hLfin]
    refine ENNReal.rpow_le_rpow (setLIntegral_mono' measurableSet_Ioc fun r hr => ?_)
      (by norm_num)
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    exact ENNReal.rpow_le_rpow
      (terminalDifference_weightedTwoFormSup_transfer S B F w _ hβ hr) (by norm_num)
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' measurableSet_Ioc fun r hr =>
      terminalDifference_weightedTwoFormSup_transfer S B F w _ hβ hr

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem terminalDifference_data_row_le {b : ℝ} (hb : 0 < b) (x : Torus2)
    (p : ℝ → Torus2 → E) (hp : Continuous (p 0)) :
    heatRowSliceSq b x p 0 ^ (1 / 2 : ℝ) ≤ ⨆ y : Torus2, ENNReal.ofReal ‖p 0 y‖ := by
  let P : C(Torus2, E) := ⟨p 0, hp⟩
  have hC : ENNReal.ofReal ‖P‖ ≤ ⨆ y : Torus2, ENNReal.ofReal ‖p 0 y‖ := by
    rw [ContinuousMap.norm_eq_iSup_norm]
    exact ofReal_iSup_le_iSup_ofReal _
  rw [difference_slice_eq_internal hb x p hp, sub_zero]
  refine le_trans ?_ hC
  have hrow : (∫ y, torusHeatKernel b (x - y) * ‖p 0 y‖ ^ 2) ≤ ‖P‖ ^ 2 := by
    have hK := (continuous_torusHeatKernel hb).comp
      (continuous_const.sub continuous_id : Continuous (fun y : Torus2 => x - y))
    calc
      _ ≤ ∫ y, torusHeatKernel b (x - y) * ‖P‖ ^ 2 :=
        integral_mono ((hK.mul (hp.norm.pow 2)).integrable_of_hasCompactSupport
            (.of_compactSpace _))
          ((hK.mul continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _))
          (fun y => mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (P.norm_coe_le_norm y) 2)
            (torusHeatKernel_pos hb _).le)
      _ = _ := by rw [integral_mul_const, integral_sub_left_eq_self, integral_torusHeatKernel hb,
        one_mul]
  refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hrow) (by norm_num)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq (norm_nonneg _)]

/-- TeX L4684–4707 and L13595–13604. Use the coupled one-word estimate
with common initial data and the terminal row limit. Transfer the curvature
factor to the stronger initial-time weight before taking the supremum. -/
theorem eventually_exists_weighted_covariantGradient_heatDifference_le
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) :
  (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
  (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
  ∀ᶠ C₀ : ℝ in atTop, ∃ C : ℝ, 0 < C ∧ ∀ {T α : ℝ}, 0 < T → α ∈ Ico (0 : ℝ) 1 →
    ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T) B →
    ∀ {p q : ℝ → Torus2 → OneFormVal E},
      IsClassicalSolOn (fun r => covLapOneForm act (B r)) (Icc 0 T) p →
      IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc 0 T) q →
      p 0 = q 0 →
      let F := fun r => curvature S (B r)
      let β := (1 - α) / 2
      let Fweighted (r : ℝ) (y : Torus2) (i j : Fin 2) := r ^ (-β) • F r y i j
      (⨆ t : Ioc 0 T, ⨆ x : Torus2, ENNReal.ofReal ((t : ℝ) ^ (α / 2) *
        ∑ j : Fin 2, ‖covD (oneFormAct act) (B t) j (fun y => q t y - p t y) x‖)) ≤
        ENNReal.ofReal C * gronwallFactor C₀ F 0 T * curvNorm S B Fweighted 0 T 1 *
          (⨆ y : Torus2, ENNReal.ofReal ‖p 0 y‖) := by
  intro hact hskew
  filter_upwards [eventually_exists_flatHeatRow_curvatureDifference_wordEnergy_le S act hact hskew,
    eventually_ge_atTop (0 : ℝ)] with C₀ henergy hC₀
  obtain ⟨C, hC, henergy⟩ := henergy 1 (Or.inl rfl)
  refine ⟨4 * C, by positivity, ?_⟩
  intro T α _hT hα B hB p q hp hq hpq F β Fweighted
  have hβ : 0 ≤ β := by dsimp only [β]; linarith [hα.2]
  let D := ⨆ y : Torus2, ENNReal.ofReal ‖p 0 y‖
  let d (r : ℝ) (y : Torus2) := q r y - p r y
  refine iSup_le fun t => iSup_le fun x => ?_
  have ht : 0 < (t : ℝ) := t.2.1
  have hsub : Icc 0 (t : ℝ) ⊆ Icc 0 T := Icc_subset_Icc_right t.2.2
  have hBt : IsYMFlowOn S (Icc 0 (t : ℝ)) B :=
    ⟨hB.1.mono (prod_mono hsub Subset.rfl), fun r hr => hB.2 r (interior_mono hsub hr)⟩
  have hpt : IsClassicalSolOn (fun r => covLapOneForm act (B r)) (Icc 0 (t : ℝ)) p :=
    ⟨hp.1.mono (prod_mono hsub Subset.rfl), fun r hr => hp.2 r (interior_mono hsub hr)⟩
  have hqt : IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc 0 (t : ℝ)) q :=
    ⟨hq.1.mono (prod_mono hsub Subset.rfl), fun r hr => hq.2 r (interior_mono hsub hr)⟩
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => d z.1 (torusProj z.2))
      (Icc 0 (t : ℝ) ×ˢ univ) := hqt.1.sub hpt.1
  have hp₀ : Continuous (p 0) :=
    (continuous_torusLift_slab (f := p) hpt.1.continuousOn).comp
      (continuous_const (y := (⟨0, le_rfl, ht.le⟩ : Icc 0 (t : ℝ))) |>.prodMk continuous_id)
  have hzero : heatRowSliceSq t x d 0 = 0 := by
    simp [heatRowSliceSq, d, hpq]
  let A := curvNorm S B F 0 t 1
  let W := curvNorm S B Fweighted 0 T 1
  let G := gronwallFactor C₀ F 0 T
  let L := ENNReal.ofReal ((t : ℝ) ^ β)
  have hA : A ≤ L * W :=
    (terminalDifference_curvNorm_transfer S B F hβ 1).trans
      (mul_le_mul_right (curvNorm_mono_interval S B Fweighted le_rfl t.2.2 1) L)
  have hE : heatRowWordEnergy (oneFormAct act) B d 0 t x 1 ≤
      (ENNReal.ofReal C * 2 * G * W * D) * L := by
    have he := henergy le_rfl ht hBt hpt hqt x
    change heatRowWordEnergy (oneFormAct act) B d 0 t x 1 ≤
      ENNReal.ofReal C * gronwallFactor C₀ F 0 t * (1 + A ^ (1 - 1 : ℕ)) *
        ((1 + A) * heatRowSliceSq t x d 0 ^ (1 / 2 : ℝ) +
          A * heatRowSliceSq t x p 0 ^ (1 / 2 : ℝ)) at he
    rw [hzero, ENNReal.zero_rpow_of_pos (by norm_num), mul_zero, zero_add,
      Nat.sub_self, pow_zero, one_add_one_eq_two] at he
    calc
      _ ≤ _ := he
      _ ≤ ENNReal.ofReal C * G * 2 * (L * W * D) := by
        exact mul_le_mul' (mul_le_mul_left (mul_le_mul_right
          (gronwallFactor_mono_interval hC₀ F le_rfl t.2.2) _) _)
          (mul_le_mul' hA (terminalDifference_data_row_le ht x p hp₀))
      _ = _ := by ac_rfl
  let N (j : Fin 2) := ‖covD (oneFormAct act) (B t) j (d t) x‖
  let K := ENNReal.ofReal C * 2 * G * W * D
  have hn (j : Fin 2) : ENNReal.ofReal ((t : ℝ) ^ (α / 2) * N j) ≤ K := by
    have h := terminalDifference_word_endpoint (oneFormAct act) ht x (B := B) (u := d) [j]
      (continuous_torusLift_slab (f := fun r =>
        covariantDerivativeWord (oneFormAct act) (B r) (d r) [j])
        (contDiffOn_covariantDerivativeWord (oneFormAct act) ht hBt.1 hd [j]).continuousOn)
    have hmul := mul_le_mul_right (h.trans hE) (ENNReal.ofReal ((t : ℝ) ^ (-β)))
    have hpow : (t : ℝ) ^ (-β) * Real.sqrt (t : ℝ) = (t : ℝ) ^ (α / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht]
      congr 1
      dsimp only [β]
      ring
    have hcancel : ENNReal.ofReal ((t : ℝ) ^ (-β)) * L = 1 := by
      rw [show L = ENNReal.ofReal ((t : ℝ) ^ β) from rfl,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← Real.rpow_add ht,
        neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
    change ENNReal.ofReal ((t : ℝ) ^ (-β)) *
      ENNReal.ofReal (Real.sqrt ((t : ℝ) - 0) ^ (1 : ℕ) * N j) ≤
        ENNReal.ofReal ((t : ℝ) ^ (-β)) * (K * L) at hmul
    rwa [pow_one, sub_zero, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
      ← mul_assoc, hpow, mul_left_comm, hcancel, mul_one] at hmul
  change ENNReal.ofReal ((t : ℝ) ^ (α / 2) * ∑ j : Fin 2, N j) ≤
    ENNReal.ofReal (4 * C) * G * W * D
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
    (fun j _ => mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _))]
  calc
    _ ≤ ∑ _j : Fin 2, K := Finset.sum_le_sum fun j _ => hn j
    _ = _ := by
      simp only [Fin.sum_univ_two, ← two_mul, K, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      rw [show ENNReal.ofReal (4 : ℝ) = 2 * 2 by norm_num]
      ac_rfl

private theorem terminalDifference_zeroOrder_pointwise_le
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {t : ℝ} (ht : 0 < t) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc 0 t ×ˢ univ))
    {p q : ℝ → Torus2 → OneFormVal E}
    (hp : IsClassicalSolOn (fun r => covLapOneForm act (B r)) (Icc 0 t) p)
    (hq : IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc 0 t) q)
    (hpq : p 0 = q 0) (x : Torus2) :
    let J := ∫ r in 0..t, curvatureKernelPotentialSup S act B r
    ‖q t x - p t x‖ ≤ J * ((⨆ y : Torus2, ‖p 0 y‖) * Real.exp J) := by
  intro J
  obtain ⟨P, _, hP, hPs⟩ := kernel_bundle_classical ht.le hp
  obtain ⟨Q, _, hQ, hQs⟩ := kernel_bundle_classical ht.le hq
  let Pot (r : ℝ) (y : Torus2) := curvatureHeatPotential S act (B r) y
  have hF : Continuous (fun z : Icc (0 : ℝ) t × Torus2 => curvature S (B z.1) z.2) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact continuous_torusLift_slab (f := fun r y => curvature S (B r) y i j)
      (contDiffOn_curvature_torusLift S ht (m := 0) (hB.of_le (by simp)) i j).continuousOn
  have hPot : Continuous (fun z : Icc (0 : ℝ) t × Torus2 => Pot z.1 z.2) :=
    ((curvatureHeatAction act).continuous.comp hF).const_smul (2 : ℝ)
  obtain ⟨R, hR, hRval⟩ := exists_continuousMap_difference_extension ht.le (u := Pot) hPot
  obtain ⟨G, hG, hGval⟩ := exists_continuousMap_difference_extension ht.le
    (u := fun r y => Pot r y (q r y))
    (hPot.clm_apply (continuous_torusLift_slab (f := q) hq.1.continuousOn))
  dsimp only [Pot] at hRval hGval
  have hB₁ (r : ℝ) (hr : r ∈ Icc 0 t) : ContDiff ℝ 1 (B r ∘ torusProj) :=
    (contDiff_torusLift_slice (f := B) hB hr).of_le (by simp)
  have hQ₂ (r : ℝ) (hr : r ∈ Icc 0 t) :
      ContDiff ℝ 2 ((Q r : Torus2 → OneFormVal E) ∘ torusProj) :=
    (contDiff_torusLift_slice (f := fun s y => Q s y) hQs.1 hr).of_le (by simp)
  have hQheat (r : ℝ) (hr : r ∈ Ioo 0 t) (y : Torus2) :
      HasDerivAt (fun s => Q s y)
        (covLap (oneFormAct act) (B r) (Q r) y + R r y (Q r y)) r := by
    have hr' := Ioo_subset_Icc_self hr
    have h := hQs.2 r (by rwa [interior_Icc]) y
    change HasDerivAt (fun s => Q s y) (covLapCurv S act (B r) (Q r) y) r at h
    rw [covLapCurv_eq_covLap_oneFormAct_add_curvatureHeatPotential S act
      (hB₁ r hr') (hQ₂ r hr'), ← hRval r hr' y] at h
    exact h
  have hInit : Q 0 = P 0 := by
    ext y
    rw [congrFun (hQ 0 ⟨le_rfl, ht.le⟩) y, congrFun (hP 0 ⟨le_rfl, ht.le⟩) y, hpq]
  have hIntegral : (∫ r in 0..t, ‖R r‖) = J := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le ht.le] at hr
    rw [ContinuousMap.norm_eq_iSup_norm, curvatureKernelPotentialSup]
    simp only [hRval r hr]
  let N : C(OneFormVal E, ℝ) := ⟨norm, continuous_norm⟩
  let M := ‖P 0‖ * Real.exp J
  have hQbound (r : ℝ) (hr : r ∈ Icc 0 t) (y : Torus2) : ‖Q r y‖ ≤ M := by
    have hsub : Icc 0 r ⊆ Icc 0 t := Icc_subset_Icc_right hr.2
    have h := norm_le_flatHeatEvolution_mul_exp_of_potential (oneFormAct act)
      (oneFormAct_skew act hskew) (B := B) (u := Q) (R := R) hr.1
      (fun s hs => hB₁ s (hsub (Ioo_subset_Icc_self hs)))
      ((hQs.1.mono (prod_mono hsub Subset.rfl)).of_le (by simp)) hR.continuousOn
      (fun s hs => hQheat s ⟨hs.1, hs.2.trans_le hr.2⟩) y
    change ‖Q r y‖ ≤ flatHeatEvolution (Real.toNNReal (r - 0)) (N.comp (Q 0)) y *
      Real.exp (∫ s in 0..r, ‖R s‖) at h
    rw [hInit] at h
    have hdata := pointwise_flatHeat_mono (Real.toNNReal (r - 0)) (f := N.comp (P 0))
      (g := ContinuousMap.const Torus2 ‖P 0‖) (fun z => (P 0).norm_coe_le_norm z) y
    rw [flatHeatEvolution_const, ContinuousMap.const_apply] at hdata
    refine h.trans ((mul_le_mul_of_nonneg_right hdata (Real.exp_pos _).le).trans ?_)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [← hIntegral, Real.exp_le_exp]
    exact intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
      (ae_of_all _ fun s => norm_nonneg (R s)) (hR.norm.intervalIntegrable 0 t)
  let D (r : ℝ) := Q r - P r
  have hDheat (r : ℝ) (hr : r ∈ Ioo 0 t) (y : Torus2) :
      HasDerivAt (fun s => D s y) (covLap (oneFormAct act) (B r) (D r) y + G r y) r := by
    have hr' := Ioo_subset_Icc_self hr
    have hP₂ : ContDiff ℝ 2 ((P r : Torus2 → OneFormVal E) ∘ torusProj) :=
      (contDiff_torusLift_slice (f := fun s z => P s z) hPs.1 hr').of_le (by simp)
    have hpd := hPs.2 r (by rwa [interior_Icc]) y
    change HasDerivAt (fun s => P s y) (covLapOneForm act (B r) (P r) y) r at hpd
    rw [← covLap_oneFormAct_eq_covLapOneForm act (hB₁ r hr') hP₂] at hpd
    refine ((hQheat r hr y).sub hpd).congr_deriv ?_
    change _ = covLap (oneFormAct act) (B r) ((Q r : Torus2 → OneFormVal E) - P r) y + G r y
    rw [covLap_sub_of_contDiff (oneFormAct act) (hB₁ r hr') (hQ₂ r hr') hP₂, Pi.sub_apply,
      hGval r hr' y, ← congrFun (hQ r hr') y, ← hRval r hr' y]
    abel
  have h := norm_le_flatHeatEvolution_add_of_skew (oneFormAct act)
    (oneFormAct_skew act hskew) (B := B) (u := D) (G := G) ht.le
    (fun r hr => hB₁ r (Ioo_subset_Icc_self hr))
    ((hQs.1.sub hPs.1).of_le (by simp)) hG.continuousOn hDheat x
  change ‖D t x‖ ≤ flatHeatEvolution (Real.toNNReal (t - 0)) (N.comp (D 0)) x +
    ∫ r in 0..t, flatHeatEvolution (Real.toNNReal (t - r)) (N.comp (G r)) x at h
  have hzero : N.comp (D 0) = 0 := by ext y; simp [N, D, hInit]
  rw [hzero, map_zero, ContinuousMap.zero_apply, zero_add] at h
  have hCont : ContinuousOn (fun r =>
      flatHeatEvolution (Real.toNNReal (t - r)) (N.comp (G r)) x) (Icc 0 t) :=
    ((continuous_eval_const x).comp (continuous_flatHeatEvolution_apply.comp
      ((continuous_real_toNNReal.comp (continuous_const.sub continuous_id)).prodMk
        (N.continuous_postcomp.comp hG)))).continuousOn
  have hForce : (∫ r in 0..t, flatHeatEvolution (Real.toNNReal (t - r)) (N.comp (G r)) x) ≤
      ∫ r in 0..t, ‖R r‖ * M := by
    refine intervalIntegral.integral_mono_on ht.le (hCont.intervalIntegrable_of_Icc ht.le)
      ((hR.norm.mul continuous_const).intervalIntegrable 0 t) fun r hr => ?_
    have hflat := pointwise_flatHeat_mono (Real.toNNReal (t - r)) (f := N.comp (G r))
      (g := ContinuousMap.const Torus2 (‖R r‖ * M)) (fun y => ?_) x
    · rwa [flatHeatEvolution_const, ContinuousMap.const_apply] at hflat
    · change ‖G r y‖ ≤ ‖R r‖ * M
      rw [hGval r hr y, ← congrFun (hQ r hr) y, ← hRval r hr y]
      exact ((R r y).le_opNorm (Q r y)).trans
        (mul_le_mul ((R r).norm_coe_le_norm y) (hQbound r hr y) (norm_nonneg _) (norm_nonneg _))
  rw [intervalIntegral.integral_mul_const, hIntegral] at hForce
  change ‖Q t x - P t x‖ ≤ _ at h
  rw [congrFun (hQ t ⟨ht.le, le_rfl⟩) x, congrFun (hP t ⟨ht.le, le_rfl⟩) x] at h
  have hData : ‖P 0‖ = ⨆ y : Torus2, ‖p 0 y‖ := by
    rw [ContinuousMap.norm_eq_iSup_norm, hP 0 ⟨le_rfl, ht.le⟩]
  simpa only [M, hData] using h.trans hForce

/-- Internal (L4684–4707, order zero). Use
`norm_le_flatHeatEvolution_mul_exp_of_potential` on the curved solution and
`norm_le_flatHeatEvolution_add_of_skew` on the difference with zero initial data.
Flat heat mass one and the curvature-potential bound give the weighted estimate. -/
theorem eventually_exists_weighted_heatDifference_zeroOrder_le
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ C : ℝ, 0 < C ∧ ∀ {T α : ℝ}, 0 < T → α ∈ Ico (0 : ℝ) 1 →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T) B →
      ∀ {p q : ℝ → Torus2 → OneFormVal E},
        IsClassicalSolOn (fun r => covLapOneForm act (B r)) (Icc 0 T) p →
        IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc 0 T) q →
        p 0 = q 0 →
        let F := fun r => curvature S (B r)
        let β := (1 - α) / 2
        let Fweighted (r : ℝ) (y : Torus2) (i j : Fin 2) := r ^ (-β) • F r y i j
        (⨆ t : Ioc 0 T, ⨆ x : Torus2,
          ENNReal.ofReal ((t : ℝ) ^ (-β) * ‖q t x - p t x‖)) ≤
          ENNReal.ofReal C * gronwallFactor C₀ F 0 T * curvNorm S B Fweighted 0 T 0 *
            (⨆ y : Torus2, ENNReal.ofReal ‖p 0 y‖) := by
  let K := 2 * ‖act.toContinuousBilinearMap‖
  have hK : 0 ≤ K := mul_nonneg zero_le_two (ContinuousLinearMap.opNorm_nonneg _)
  filter_upwards [eventually_ge_atTop K] with C₀ hC₀
  refine ⟨K + 1, by linarith, ?_⟩
  intro T α _hT hα B hB p q hp hq hpq F β Fweighted
  have hβ : 0 ≤ β := by dsimp only [β]; linarith [hα.2]
  refine iSup_le fun t => iSup_le fun x => ?_
  have ht : 0 < (t : ℝ) := t.2.1
  have hsub : Icc 0 (t : ℝ) ⊆ Icc 0 T := Icc_subset_Icc_right t.2.2
  have hpt : IsClassicalSolOn (fun r => covLapOneForm act (B r)) (Icc 0 (t : ℝ)) p :=
    ⟨hp.1.mono (prod_mono hsub Subset.rfl), fun r hr => hp.2 r (interior_mono hsub hr)⟩
  have hqt : IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc 0 (t : ℝ)) q :=
    ⟨hq.1.mono (prod_mono hsub Subset.rfl), fun r hr => hq.2 r (interior_mono hsub hr)⟩
  let J := ∫ r in 0..t, curvatureKernelPotentialSup S act B r
  let M := ⨆ y : Torus2, ‖p 0 y‖
  let W := curvNorm S B Fweighted 0 T 0
  have hpoint : ‖q t x - p t x‖ ≤ J * (M * Real.exp J) :=
    terminalDifference_zeroOrder_pointwise_le S act hskew ht
      (hB.1.mono (prod_mono hsub Subset.rfl)) hpt hqt hpq x
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg ht.le fun r _ =>
    Real.iSup_nonneg fun y => norm_nonneg (curvatureHeatPotential S act (B r) y)
  have hM : 0 ≤ M := Real.iSup_nonneg fun y => norm_nonneg (p 0 y)
  have hExp : ENNReal.ofReal (Real.exp J) ≤ gronwallFactor C₀ F 0 T := by
    have he := ofReal_exp_curvatureHeatPotential_act_le_gronwallFactor S act B zero_le_one ht.le
    rw [one_mul, one_mul] at he
    exact he.trans ((gronwallFactor_mono_const hC₀ F 0 t).trans
      (gronwallFactor_mono_interval (hK.trans hC₀) F le_rfl t.2.2))
  have hI : ENNReal.ofReal J ≤ ENNReal.ofReal K * (ENNReal.ofReal ((t : ℝ) ^ β) * W) :=
    (terminalDifference_potential_integral_le S act B ht.le).trans
      (mul_le_mul' le_rfl ((twoFormL1LinfNorm_le_curvNorm S B F 0 t 0).trans
        ((terminalDifference_curvNorm_transfer S B F hβ 0).trans
          (mul_le_mul_right (curvNorm_mono_interval S B Fweighted le_rfl t.2.2 0) _))))
  have hpow : 0 ≤ (t : ℝ) ^ (-β) := Real.rpow_nonneg ht.le _
  have hweighted : ENNReal.ofReal ((t : ℝ) ^ (-β) * J) ≤ ENNReal.ofReal (K + 1) * W := by
    rw [ENNReal.ofReal_mul hpow]
    calc
      _ ≤ ENNReal.ofReal ((t : ℝ) ^ (-β)) *
          (ENNReal.ofReal K * (ENNReal.ofReal ((t : ℝ) ^ β) * W)) := mul_le_mul' le_rfl hI
      _ = ENNReal.ofReal K * W := by
        rw [mul_left_comm, ← mul_assoc (ENNReal.ofReal ((t : ℝ) ^ (-β))),
          ← ENNReal.ofReal_mul hpow, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero,
          ENNReal.ofReal_one, one_mul]
      _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)) le_rfl
  calc
    _ ≤ ENNReal.ofReal ((t : ℝ) ^ (-β) * (J * (M * Real.exp J))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpoint hpow)
    _ = ENNReal.ofReal ((t : ℝ) ^ (-β) * J) * (ENNReal.ofReal M * ENNReal.ofReal (Real.exp J)) := by
      rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg hpow hJ), ENNReal.ofReal_mul hM]
    _ ≤ (ENNReal.ofReal (K + 1) * W) *
        ((⨆ y : Torus2, ENNReal.ofReal ‖p 0 y‖) * gronwallFactor C₀ F 0 T) :=
      mul_le_mul' hweighted (mul_le_mul' (ofReal_iSup_le_iSup_ofReal _) hExp)
    _ = _ := by
      dsimp only [W]
      ac_rfl

end YangMillsGlobal.Proofs
