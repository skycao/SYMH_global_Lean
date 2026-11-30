/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.CovLap
public import YangMillsGlobal.Frozen.Heat.CovLapCurv
public import YangMillsGlobal.Frozen.Heat.IsClassicalSolOn
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Section9.TorusHeatKernel
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Heat.IteratedCovariantKernelComparison

import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import YangMillsGlobal.Heat.CurvaturePotentialWordLeibniz
import YangMillsGlobal.Heat.HigherCurvatureKernelComparison
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel
import YangMillsGlobal.YMFlow.TorusCalculus

/-!
# Pair energy for the curvature difference

The ordered covariant derivatives of the difference and the scaled componentwise solution
give a time-weighted scalar subsolution. Comparison with flat heat flow bounds its energy
on a positive slab, following TeX L4492–4599 and L4600–4646.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology Interval
open scoped ContDiff

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private noncomputable abbrev curvatureDifferencePairLift {W : Type*} (u : ℝ → Torus2 → W)
    (p : ℝ × (Fin 2 → ℝ)) : W := u p.1 (torusProj p.2)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
private theorem curvatureDifferencePair_word_const_smul
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤)
    (c : ℝ) (u : Torus2 → E) (w : List (Fin 2)) :
    covariantDerivativeWord act A (fun z => c • u z) w =
      fun z => c • covariantDerivativeWord act A u w z := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    funext x
    simp only [covariantDerivativeWord, ih, covD, torusPartial,
      deriv_fun_const_smul_field, map_smul, smul_add]

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
private theorem curvatureDifferencePair_energy_const_smul
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤)
    {c : ℝ} (hc : 0 ≤ c) (u : Torus2 → E) (j : ℕ) (x : Torus2) :
    covariantWordEnergy act A (fun z => c • u z) j x =
      c ^ 2 * covariantWordEnergy act A u j x := by
  simp only [covariantWordEnergy, curvatureDifferencePair_word_const_smul, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hc, mul_pow, List.sum_map_mul_left]

private theorem curvatureDifferencePair_word_sub
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {A : Torus2 → OneFormVal 𝔤}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj)) {q p : Torus2 → E}
    (hq : ContDiff ℝ (⊤ : ℕ∞) (q ∘ torusProj))
    (hp : ContDiff ℝ (⊤ : ℕ∞) (p ∘ torusProj)) (w : List (Fin 2)) :
    covariantDerivativeWord act A (q - p) w =
      covariantDerivativeWord act A q w - covariantDerivativeWord act A p w := by
  have hword {u : Torus2 → E} (hu : ContDiff ℝ (⊤ : ℕ∞) (u ∘ torusProj))
      (v : List (Fin 2)) : ContDiff ℝ (⊤ : ℕ∞) (covariantDerivativeWord act A u v ∘ torusProj) := by
    induction v with
    | nil => exact hu
    | cons i v ih => exact contDiff_covD_comp_torusProj act hA (by simpa using ih) i
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [covariantDerivativeWord, ih]
    exact covD_sub_of_contDiff act A
      ((hword hq w).of_le (by simp)) ((hword hp w).of_le (by simp)) i

private theorem curvatureDifferencePair_sqrt_energy_le
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {A : Torus2 → OneFormVal 𝔤}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj)) {q p : Torus2 → E}
    (hq : ContDiff ℝ (⊤ : ℕ∞) (q ∘ torusProj))
    (hp : ContDiff ℝ (⊤ : ℕ∞) (p ∘ torusProj)) {scl : ℝ} (hpos : 0 < scl) (hle : scl ≤ 1)
    (j : ℕ) (x : Torus2) :
    Real.sqrt (covariantWordEnergy act A q j x) ≤
      (2 / scl) * Real.sqrt (covariantWordEnergy act A (q - p) j x +
        covariantWordEnergy act A (fun z => scl • p z) j x) := by
  let f (u : Torus2 → E) (w : List (Fin 2)) := ‖covariantDerivativeWord act A u w x‖ ^ 2
  have hterm (w : List (Fin 2)) : f q w ≤ 2 * (f (q - p) w + f p w) := by
    let Q := covariantDerivativeWord act A q w x
    let P := covariantDerivativeWord act A p w x
    have h := norm_add_le (Q - P) P
    rw [sub_add_cancel] at h
    have hsq := pow_le_pow_left₀ (norm_nonneg Q) h 2
    have hw := congrFun (curvatureDifferencePair_word_sub act hA hq hp w) x
    change covariantDerivativeWord act A (q - p) w x = Q - P at hw
    simp only [f, hw]
    nlinarith only [hsq, sq_nonneg (‖Q - P‖ - ‖P‖)]
  have henergy (u : Torus2 → E) : 0 ≤ covariantWordEnergy act A u j x :=
    covariantWordEnergy_nonneg _ _ _ _ _
  have hs := List.sum_le_sum (l := covariantDerivativeWords j) (fun w _ => hterm w)
  simp only [List.sum_map_mul_left, List.sum_map_add] at hs
  change covariantWordEnergy act A q j x ≤
    2 * (covariantWordEnergy act A (q - p) j x + covariantWordEnergy act A p j x) at hs
  have hpair := add_nonneg (henergy (q - p)) (henergy (fun z => scl • p z))
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (by positivity) (Real.sqrt_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (henergy q), Real.sq_sqrt hpair,
    curvatureDifferencePair_energy_const_smul act A hpos.le]
  have hscale : scl ^ 2 ≤ 1 := pow_le_one₀ hpos.le hle
  have hd := mul_le_mul_of_nonneg_right hscale (henergy (q - p))
  rw [div_pow]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (sq_pos_of_pos hpos)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg scl), hd,
    mul_nonneg (sq_nonneg scl) (henergy p), henergy (q - p)]

private theorem curvatureDifferencePair_oneForm_rate_le
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔤) (j : ℕ) (x : Torus2) :
    scalarWordCurvatureRate S (oneFormAct act) A j x ≤ scalarWordCurvatureRate S act A j x := by
  have hbilin {W : Type _} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
      (f : 𝔤 →ₗ[ℝ] W →ₗ[ℝ] W) {C : ℝ} (hC : 0 ≤ C)
      (hf : ∀ X u, ‖f X u‖ ≤ C * ‖X‖ * ‖u‖) : ‖f.toContinuousBilinearMap‖ ≤ C :=
    ContinuousLinearMap.opNorm_le_bound _ hC fun X =>
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (norm_nonneg _)) (hf X)
  have hnorm := hbilin (W := OneFormVal E) (oneFormAct act)
    (norm_nonneg act.toContinuousBilinearMap) (fun X u => by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_pow, oneFormAct_apply_apply]
      exact pow_le_pow_left₀ (norm_nonneg _) (act.toContinuousBilinearMap.le_opNorm₂ X (u i)) 2)
  unfold scalarWordCurvatureRate
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm (by norm_num))
    (Real.sqrt_nonneg _)

private theorem curvatureDifferencePair_energy_deriv
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {a t : ℝ} (hat : a < t) {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → E}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (curvatureDifferencePairLift B) (Icc a t ×ˢ univ))
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (curvatureDifferencePairLift u) (Icc a t ×ˢ univ))
    {r : ℝ} (hr : r ∈ Icc a t) (x : Torus2) (j : ℕ) (G : List (Fin 2) → E)
    (hd : ∀ w, HasDerivAt (fun v => covariantDerivativeWord act (B v) (u v) w x)
      (covLap act (B r) (covariantDerivativeWord act (B r) (u r) w) x +
        (scalarHeatWordForcing S act (B r) (u r) w x + G w)) r) :
    let e (i : ℕ) (v : ℝ) := covariantWordEnergy act (B v) (u v) i
    let W := covariantWordForcingWork S act (B r) (u r) j x +
      ((covariantDerivativeWords j).map fun w =>
        inner ℝ (covariantDerivativeWord act (B r) (u r) w x) (G w)).sum
    HasDerivAt (fun v => e j v x) (flatLap (e j r) x + 2 * W - 2 * e (j + 1) r x) r := by
  intro e W
  let U (w : List (Fin 2)) (v : ℝ) := covariantDerivativeWord act (B v) (u v) w
  let F (w : List (Fin 2)) := scalarHeatWordForcing S act (B r) (u r) w x
  let H (w : List (Fin 2)) := ∑ i : Fin 2, ‖U (i :: w) r x‖ ^ 2
  have hA : ContDiff ℝ 1 (B r ∘ torusProj) :=
    (contDiff_torusLift_slice (f := B) hB hr).of_le (by simp)
  have hU (w : List (Fin 2)) : ContDiff ℝ 2 (U w r ∘ torusProj) :=
    (contDiff_torusLift_slice (f := U w) (contDiffOn_covariantDerivativeWord act hat hB hu w)
      hr).of_le (by simp)
  have hD (w : List (Fin 2)) : HasDerivAt (fun v => ‖U w v x‖ ^ 2)
      (flatLap (fun z => ‖U w r z‖ ^ 2) x + 2 * inner ℝ (U w r x) (F w + G w) - 2 * H w) r := by
    have h := hasDerivAt_norm_sq_covHeat_of_skew act hSkew hA (hU w) x (hd w)
    rw [add_sub_cancel_left] at h
    exact h
  have hH : e (j + 1) r x = ((covariantDerivativeWords j).map H).sum := by
    have hsum (L : List (List (Fin 2))) :
        ((L.flatMap fun w => [0 :: w, 1 :: w]).map (fun w => ‖U w r x‖ ^ 2)).sum =
          (L.map H).sum := by
      induction L with
      | nil => rfl
      | cons w L ih =>
        simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, add_zero, ih, H, Fin.sum_univ_two]
    exact hsum (covariantDerivativeWords j)
  have hW : ((covariantDerivativeWords j).map fun w => inner ℝ (U w r x) (F w + G w)).sum = W := by
    simp only [W, covariantWordForcingWork, inner_add_right, List.sum_map_add, U, F]
  rw [← hW, hH]
  exact terminalWord_energy_sum_deriv (covariantDerivativeWords j)
    (fun w v z => ‖U w v z‖ ^ 2) _ H r x (fun w => (hU w).norm_sq (𝕜 := ℝ)) hD

private noncomputable def curvatureDifferencePairWork
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔤) (q d v : Torus2 → OneFormVal E) (j : ℕ) (x : Torus2) : ℝ :=
  covariantWordForcingWork S (oneFormAct act) A d j x +
    ((covariantDerivativeWords j).map fun w =>
      inner ℝ (covariantDerivativeWord (oneFormAct act) A d w x)
        (curvaturePotentialWordForcing S act A q w x)).sum +
    covariantWordForcingWork S (oneFormAct act) A v j x

private theorem curvatureDifferencePair_work_le
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    {A : Torus2 → OneFormVal 𝔤} (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    {q p : Torus2 → OneFormVal E} (hq : ContDiff ℝ (⊤ : ℕ∞) (q ∘ torusProj))
    (hp : ContDiff ℝ (⊤ : ℕ∞) (p ∘ torusProj))
    {scl : ℝ} (hpos : 0 < scl) (hle : scl ≤ 1) (j : ℕ) (x : Torus2) :
    let d := q - p
    let v := fun z => scl • p z
    let X (i : ℕ) := Real.sqrt (covariantWordEnergy (oneFormAct act) A d i x +
      covariantWordEnergy (oneFormAct act) A v i x)
    curvatureDifferencePairWork S act A q d v j x ≤
      (2 * (4 : ℝ) ^ j) * ∑ i ∈ Finset.range (j + 1),
        ((2 / scl) * scalarWordCurvatureRate S act A i x) * X j * X (j - i) := by
  intro d v X
  let act₁ := oneFormAct act
  let c (i : ℕ) := scalarWordCurvatureRate S act A i x
  let M := ∑ i ∈ Finset.range (j + 1), c i * X j * X (j - i)
  have hc (i : ℕ) : 0 ≤ c i := by dsimp only [c, scalarWordCurvatureRate]; positivity
  have hX (i : ℕ) : 0 ≤ X i := Real.sqrt_nonneg _
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (hc i) (hX j)) (hX (j - i))
  have he (u : Torus2 → OneFormVal E) (i : ℕ) : 0 ≤ covariantWordEnergy act₁ A u i x :=
    covariantWordEnergy_nonneg _ _ _ _ _
  have hd (i : ℕ) : Real.sqrt (covariantWordEnergy act₁ A d i x) ≤ X i :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (he v i))
  have hv (i : ℕ) : Real.sqrt (covariantWordEnergy act₁ A v i x) ≤ X i :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_left (he d i))
  have hqX (i : ℕ) : Real.sqrt (covariantWordEnergy act₁ A q i x) ≤ (2 / scl) * X i :=
    curvatureDifferencePair_sqrt_energy_le act₁ hA hq hp hpos hle i x
  have hcomm (u : Torus2 → OneFormVal E)
      (hu : ∀ i, Real.sqrt (covariantWordEnergy act₁ A u i x) ≤ X i) :
      covariantWordForcingWork S act₁ A u j x ≤ (4 : ℝ) ^ j * M := by
    refine (covariantWordForcingWork_le S act₁ A u j x).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (Finset.sum_le_sum fun i _ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ j))
        fun i _ _ => mul_nonneg (mul_nonneg (hc i) (hX j)) (hX (j - i)))
    exact mul_le_mul (mul_le_mul (curvatureDifferencePair_oneForm_rate_le S act A i x)
      (hu j) (Real.sqrt_nonneg _) (hc i)) (hu (j - i)) (Real.sqrt_nonneg _)
      (mul_nonneg (hc i) (hX j))
  have hword (w : List (Fin 2)) (hw : w ∈ covariantDerivativeWords j) :
      inner ℝ (covariantDerivativeWord act₁ A d w x)
        (curvaturePotentialWordForcing S act A q w x) ≤ (2 : ℝ) ^ j * (2 / scl) * M := by
    have hlen := mem_covariantDerivativeWords_iff.mp hw
    have hW := norm_covariantDerivativeWord_curvatureHeatPotential_le S act hLie hA hq w x
    rw [covariantDerivativeWord_curvatureHeatPotential_eq S act hLie hA hq, hlen] at hW
    have hU := Real.le_sqrt_of_sq_le (norm_sq_covariantDerivativeWord_le_energy act₁ A d x w)
    rw [hlen] at hU
    have hbound : ‖curvaturePotentialWordForcing S act A q w x‖ ≤
        (2 : ℝ) ^ j * ∑ i ∈ Finset.range (j + 1), c i * ((2 / scl) * X (j - i)) :=
      hW.trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hqX (j - i)) (hc i))
        (by positivity))
    refine (real_inner_le_norm _ _).trans
      ((mul_le_mul (hU.trans (hd j)) hbound (norm_nonneg _) (hX j)).trans_eq ?_)
    dsimp only [M]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hcount (l : ℕ) : (covariantDerivativeWords l).length = 2 ^ l := by
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [covariantDerivativeWords, List.length_flatMap]
      simp [ih, pow_succ, Nat.mul_comm]
  let work (w : List (Fin 2)) := inner ℝ (covariantDerivativeWord act₁ A d w x)
    (curvaturePotentialWordForcing S act A q w x)
  have hpot : ((covariantDerivativeWords j).map work).sum ≤
      (2 : ℝ) ^ j * ((2 : ℝ) ^ j * (2 / scl) * M) := by
    have h := List.sum_le_length_nsmul ((covariantDerivativeWords j).map work)
      ((2 : ℝ) ^ j * (2 / scl) * M) (by
        intro y hy
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
        exact hword w hw)
    simpa only [List.length_map, hcount, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] using h
  have hcoef : (2 : ℝ) ≤ 2 / scl := (le_div_iff₀ hpos).2 (by linarith)
  have hfactor : 2 + 2 / scl ≤ 2 * (2 / scl) := by linarith
  calc
    _ ≤ (4 : ℝ) ^ j * M + (2 : ℝ) ^ j * ((2 : ℝ) ^ j * (2 / scl) * M) +
        (4 : ℝ) ^ j * M := add_le_add (add_le_add (hcomm d hd) hpot) (hcomm v hv)
    _ = (2 + 2 / scl) * ((4 : ℝ) ^ j * M) := by
      have hpow : (2 : ℝ) ^ j * 2 ^ j = 4 ^ j := by rw [← mul_pow]; norm_num
      calc
        _ = (4 : ℝ) ^ j * M + ((2 : ℝ) ^ j * 2 ^ j) * (2 / scl) * M + 4 ^ j * M := by ring
        _ = _ := by rw [hpow]; ring
    _ ≤ (2 * (2 / scl)) * ((4 : ℝ) ^ j * M) :=
      mul_le_mul_of_nonneg_right hfactor (mul_nonneg (by positivity) hM)
    _ = _ := by
      dsimp only [M]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring

private theorem curvatureDifferencePair_evolution
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {a t T : ℝ} (ha : 0 < a) (hat : a < t) (ht : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p q : ℝ → Torus2 → OneFormVal E}
    (hp : IsClassicalSolOn (fun r => covLap (oneFormAct act) (B r)) (Icc a t) p)
    (hq : IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc a t) q)
    (scl : ℝ) {r : ℝ} (hr : r ∈ Ioo a t) (j : ℕ) (x : Torus2) :
    let d (v : ℝ) := q v - p v
    let v (u : ℝ) (z : Torus2) := scl • p u z
    let e (i : ℕ) (u : ℝ) z := covariantWordEnergy (oneFormAct act) (B u) (d u) i z +
      covariantWordEnergy (oneFormAct act) (B u) (v u) i z
    HasDerivAt (fun u => e j u x)
      (flatLap (e j r) x + 2 * curvatureDifferencePairWork S act (B r) (q r) (d r) (v r) j x -
        2 * e (j + 1) r x) r := by
  intro d v e
  let act₁ := oneFormAct act
  let G (u : ℝ) (z : Torus2) := curvatureHeatPotential S act (B u) z (q u z)
  have hBs : ContDiffOn ℝ (⊤ : ℕ∞) (curvatureDifferencePairLift B) (Icc a t ×ˢ univ) :=
    hB.1.mono (fun _ hy => ⟨⟨ha.trans_le hy.1.1, hy.1.2.trans ht⟩, hy.2⟩)
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (curvatureDifferencePairLift d) (Icc a t ×ˢ univ) :=
    hq.1.sub hp.1
  have hv : ContDiffOn ℝ (⊤ : ℕ∞) (curvatureDifferencePairLift v) (Icc a t ×ˢ univ) :=
    hp.1.const_smul scl
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) (curvatureDifferencePairLift G) (Icc a t ×ˢ univ) := by
    let F (y : ℝ × (Fin 2 → ℝ)) := curvature S (B y.1) (torusProj y.2)
    have hFc : ContDiffOn ℝ (⊤ : ℕ∞) F (Icc a t ×ˢ univ) :=
      contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun l =>
        contDiffOn_curvature_torusLift S hat (m := (⊤ : ℕ∞)) (by simpa using hBs) i l
    have h := ((curvatureHeatAction act).contDiff.comp_contDiffOn hFc).clm_apply hq.1
    simpa only [G, curvatureDifferencePairLift, curvatureHeatPotential, smul_apply,
      Function.comp_apply, F] using h.const_smul (2 : ℝ)
  have hrI := Ioo_subset_Icc_self hr
  have hrInt : r ∈ interior (Icc a t) := by rwa [interior_Icc]
  have hA := contDiff_torusLift_slice (f := B) hBs hrI
  have hq' := contDiff_torusLift_slice (f := q) hq.1 hrI
  have hp' := contDiff_torusLift_slice (f := p) hp.1 hrI
  have hdd (z : Torus2) : HasDerivAt (fun u => d u z) (covLap act₁ (B r) (d r) z + G r z) r := by
    have h := (hq.2 r hrInt z).sub (hp.2 r hrInt z)
    change HasDerivAt _ (covLapCurv S act (B r) (q r) z - covLap act₁ (B r) (p r) z) r at h
    rw [covLapCurv_eq_covLap_oneFormAct_add_curvatureHeatPotential S act
      (hA.of_le (by simp)) (hq'.of_le (by simp))] at h
    refine h.congr_deriv ?_
    change _ = covLap act₁ (B r) (q r - p r) z + G r z
    rw [covLap_sub_of_contDiff act₁ (hA.of_le (by simp)) (hq'.of_le (by simp))
      (hp'.of_le (by simp))]
    change covLap act₁ (B r) (q r) z + G r z - covLap act₁ (B r) (p r) z = _
    simp only [Pi.sub_apply]
    abel
  have hdv (z : Torus2) :
      HasDerivAt (fun u => v u z) (covLap act₁ (B r) (v r) z + (0 : OneFormVal E)) r := by
    refine ((hp.2 r hrInt z).const_smul scl).congr_deriv ?_
    simp only [add_zero, covLap, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (congrFun (curvatureDifferencePair_word_const_smul act₁ (B r) scl (p r) [i, i]) z).symm
  have hD (w : List (Fin 2)) := hasDerivAt_covariantDerivativeWord_forced_evolution_of_isYMFlowOn
    S act₁ (oneFormAct_bracket S act hLie) ha hat ht hB hd hG hr hdd w x
  have hdE := curvatureDifferencePair_energy_deriv S act₁ (oneFormAct_skew act hSkew)
    hat hBs hd hrI x j (curvaturePotentialWordForcing S act (B r) (q r) · x) (fun w => by
      rw [← covariantDerivativeWord_curvatureHeatPotential_eq S act hLie hA hq']
      exact hD w)
  have hvE := curvatureDifferencePair_energy_deriv S act₁ (oneFormAct_skew act hSkew)
    hat hBs hv hrI x j (fun _ => 0) (fun w => by
      have h := hasDerivAt_covariantDerivativeWord_forced_evolution_of_isYMFlowOn
        S act₁ (oneFormAct_bracket S act hLie) ha hat ht hB hv
        (G := fun _ _ => 0) contDiffOn_const hr hdv w x
      have hz : covariantDerivativeWord act₁ (B r) (fun _ => 0) w x = 0 := by
        simpa only [zero_smul] using congrFun
          (curvatureDifferencePair_word_const_smul act₁ (B r) 0 (p r) w) x
      simpa only [hz] using h)
  simp only [inner_zero_right, List.map_const', List.sum_replicate, nsmul_zero, add_zero] at hvE
  let energy (b : Bool) (u : ℝ) := covariantWordEnergy act₁ (B u) (if b then v u else d u) j
  let work (b : Bool) := if b then covariantWordForcingWork S act₁ (B r) (v r) j x else
    covariantWordForcingWork S act₁ (B r) (d r) j x +
      ((covariantDerivativeWords j).map fun w =>
        inner ℝ (covariantDerivativeWord act₁ (B r) (d r) w x)
          (curvaturePotentialWordForcing S act (B r) (q r) w x)).sum
  let dissipation (b : Bool) :=
    covariantWordEnergy act₁ (B r) (if b then v r else d r) (j + 1) x
  have hsmooth (b : Bool) : ContDiff ℝ 2 (energy b r ∘ torusProj) := by
    cases b
    · exact (contDiff_torusLift_slice (f := energy false)
        (contDiffOn_terminalWord_energy act₁ hat hBs hd j) hrI).of_le (by simp)
    · exact (contDiff_torusLift_slice (f := energy true)
        (contDiffOn_terminalWord_energy act₁ hat hBs hv j) hrI).of_le (by simp)
  have henergy (b : Bool) : HasDerivAt (fun u => energy b u x)
      (flatLap (energy b r) x + 2 * work b - 2 * dissipation b) r := by
    cases b
    · exact hdE
    · exact hvE
  have h := terminalWord_energy_sum_deriv [false, true] energy work dissipation r x hsmooth henergy
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    energy, work, dissipation, Bool.false_eq_true, ite_false, ite_true, e,
    curvatureDifferencePairWork, act₁] using h

private theorem curvatureDifferencePair_scaled_control
    {s t : ℝ} {γ : ℝ} (hγ : 0 ≤ γ) (c : ℕ → ℝ → ℝ) (k : ℕ) :
    Real.sqrt (∫ r in s..t, (r - s) * (γ * c 0 r) ^ 2) +
        ∑ i ∈ Finset.Ico 1 (k + 1), (∫ r in s..t, Real.sqrt (r - s) ^ i * (γ * c i r)) =
      γ * (Real.sqrt (∫ r in s..t, (r - s) * c 0 r ^ 2) +
        ∑ i ∈ Finset.Ico 1 (k + 1), (∫ r in s..t, Real.sqrt (r - s) ^ i * c i r)) := by
  have hsq : (∫ r in s..t, (r - s) * (γ * c 0 r) ^ 2) =
      γ ^ 2 * (∫ r in s..t, (r - s) * c 0 r ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact congrArg (fun f : ℝ → ℝ => ∫ r in s..t, f r) (funext fun r => by ring)
  rw [hsq, Real.sqrt_mul (sq_nonneg γ), Real.sqrt_sq hγ, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  exact congrArg (fun f : ℝ → ℝ => ∫ r in s..t, f r) (funext fun r => by ring)

private theorem curvatureDifferencePair_weighted_le_flat
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {s a t T : ℝ} (hs : 0 < s) (hsa : s < a) (hat : a < t) (ht : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p q : ℝ → Torus2 → OneFormVal E}
    (hp : IsClassicalSolOn (fun r => covLap (oneFormAct act) (B r)) (Icc a t) p)
    (hq : IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc a t) q)
    {scl : ℝ} (hpos : 0 < scl) (hle : scl ≤ 1) (k : ℕ) (x : Torus2) :
    let N := scalarTerminalWordCurvatureControl S act B s t (k + 1)
    let I := ∫ r in a..t, scalarWordCurvatureSup S act B 0 r
    let ρ := (1 + (2 / scl) * N)⁻¹ ^ 2 / ((k : ℝ) + 1)
    0 ≤ N ∧ 0 ≤ I ∧ (ρ * (t - a)) ^ k *
        (covariantWordEnergy (oneFormAct act) (B t) (fun z => q t z - p t z) k x +
          scl ^ 2 * covariantWordEnergy (oneFormAct act) (B t) (p t) k x) ≤
      Real.exp (8 * I / scl + terminalWordRateBudget k) *
        ∫ z, torusHeatKernel (t - a) (x - z) * (‖q a z - p a z‖ ^ 2 + scl ^ 2 * ‖p a z‖ ^ 2) := by
  intro N I ρ
  let γ := 2 / scl
  let act₁ := oneFormAct act
  let d (r : ℝ) := q r - p r
  let v (r : ℝ) (z : Torus2) := scl • p r z
  let e (j : ℕ) (r : ℝ) (z : Torus2) :=
    covariantWordEnergy act₁ (B r) (d r) j z + covariantWordEnergy act₁ (B r) (v r) j z
  let c (i : ℕ) (r : ℝ) := γ * scalarWordCurvatureSup S act B i r
  let P := terminalWordEnergySum e a ρ k
  let M := 2 * (4 : ℝ) ^ k
  let R (r : ℝ) := ∑ i ∈ Finset.Ico 1 (k + 1), Real.sqrt (ρ * (r - a)) ^ i * c i r
  let α (r : ℝ) :=
    4 * c 0 r + (k : ℝ) * (M ^ 2 * ((ρ * (r - a)) * c 0 r ^ 2) + 2 * M * R r)
  have hBs : ContDiffOn ℝ (⊤ : ℕ∞) (curvatureDifferencePairLift B) (Icc s t ×ˢ univ) :=
    hB.1.mono (fun _ hy => ⟨⟨hs.trans_le hy.1.1, hy.1.2.trans ht⟩, hy.2⟩)
  have hSub := Icc_subset_Icc_left (b := t) hsa.le
  have hBa : ContDiffOn ℝ (⊤ : ℕ∞) (curvatureDifferencePairLift B) (Icc a t ×ˢ univ) :=
    hBs.mono (prod_mono hSub subset_rfl)
  have hProfile (i : ℕ) := terminalWord_curvature_profile S act (hsa.trans hat) hBs i
  have hC (i : ℕ) : ContinuousOn (c i) (Icc s t) := (hProfile i).1.const_mul γ
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hSup (i : ℕ) (r : ℝ) : 0 ≤ scalarWordCurvatureSup S act B i r :=
    Real.iSup_nonneg fun _ => norm_nonneg _
  have hc (i : ℕ) (r : ℝ) : 0 ≤ c i r := mul_nonneg hγ.le (hSup i r)
  have hControl := terminalWord_scaled_curvature_rates hsa.le hat c hC hc k
  dsimp only at hControl
  rw [curvatureDifferencePair_scaled_control hγ.le (scalarWordCurvatureSup S act B) k] at hControl
  obtain ⟨hN', hρ, hρk, hSq, hR⟩ : 0 ≤ γ * N ∧ 0 < ρ ∧ (k : ℝ) * ρ ≤ 1 ∧
      (∫ r in a..t, (ρ * (r - a)) * c 0 r ^ 2) ≤ 1 ∧ (∫ r in a..t, R r) ≤ k := hControl
  have hN : 0 ≤ N := nonneg_of_mul_nonneg_right hN' hγ
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg hat.le fun r _ => hSup 0 r
  have he (j : ℕ) : ContDiffOn ℝ (⊤ : ℕ∞) (curvatureDifferencePairLift (e j))
      (Icc a t ×ˢ univ) :=
    (contDiffOn_terminalWord_energy act₁ hat hBa (hq.1.sub hp.1) j).add
      (contDiffOn_terminalWord_energy act₁ hat hBa (hp.1.const_smul scl) j)
  have heNonneg (j : ℕ) (r : ℝ) (z : Torus2) : 0 ≤ e j r z :=
    add_nonneg (covariantWordEnergy_nonneg _ _ _ _ _) (covariantWordEnergy_nonneg _ _ _ _ _)
  have hP : ContDiffOn ℝ 2 (curvatureDifferencePairLift P) (Icc a t ×ˢ univ) := by
    have hweight : ContDiff ℝ 2 (fun y : ℝ × (Fin 2 → ℝ) => ρ * (y.1 - a)) :=
      contDiff_const.mul (contDiff_fst.sub contDiff_const)
    change ContDiffOn ℝ 2 (fun y : ℝ × (Fin 2 → ℝ) =>
      ∑ j ∈ Finset.range (k + 1), (ρ * (y.1 - a)) ^ j * e j y.1 (torusProj y.2)) _
    exact ContDiffOn.sum fun j _ => (hweight.pow j).contDiffOn.mul ((he j).of_le (by simp))
  have hη : ContinuousOn (fun r => ρ * (r - a)) (Icc a t) :=
    (continuousOn_id.sub continuousOn_const).const_mul _
  have hRcont : ContinuousOn R (Icc a t) := continuousOn_finsetSum _ fun i _ =>
    ((Real.continuous_sqrt.comp_continuousOn hη).pow i).mul ((hC i).mono hSub)
  have hSqcont : ContinuousOn (fun r => (ρ * (r - a)) * c 0 r ^ 2) (Icc a t) :=
    hη.mul (((hC 0).mono hSub).pow 2)
  have hα : ContinuousOn α (Icc a t) :=
    (((hC 0).mono hSub).const_mul 4).add
      (((hSqcont.const_mul (M ^ 2)).add (hRcont.const_mul (2 * M))).const_mul (k : ℝ))
  have hde (r : ℝ) (hr : r ∈ Ioo a t) (z : Torus2) :
      ∃ u, HasDerivAt (fun b => P b z) u r ∧ u - flatLap (P r) z ≤ α r * P r z := by
    let W (j : ℕ) := curvatureDifferencePairWork S act (B r) (q r) (d r) (v r) j z
    have hr' := Ioo_subset_Icc_self hr
    have hA := contDiff_torusLift_slice (f := B) hBa hr'
    have hq' := contDiff_torusLift_slice (f := q) hq.1 hr'
    have hp' := contDiff_torusLift_slice (f := p) hp.1 hr'
    have h := terminalWord_weighted_differential_le hr.1 hρ.le hρk e W (fun i => c i r)
      (fun j => heNonneg j r z) (fun i => hc i r)
      (fun j => (contDiff_torusLift_slice (f := e j) (he j) hr').of_le (by simp))
      (fun j => curvatureDifferencePair_evolution S act hLie hSkew (hs.trans hsa) hat ht hB
        hp hq scl hr j z)
      (fun j => (curvatureDifferencePair_work_le S act hLie hA hq' hp' hpos hle j z).trans
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ((hProfile i).2 r (hSub hr') z) hγ.le)
              (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (by positivity)))
    simpa only [α, M, R, P, mul_assoc] using h
  have hInt : (∫ r in a..t, α r) ≤ 8 * I / scl + terminalWordRateBudget k := by
    have hI₀ := ((hC 0).mono hSub).intervalIntegrable_of_Icc (μ := volume) hat.le
    have hI₁ := hSqcont.intervalIntegrable_of_Icc (μ := volume) hat.le
    have hI₂ := hRcont.intervalIntegrable_of_Icc (μ := volume) hat.le
    change (∫ r in a..t, 4 * c 0 r + (k : ℝ) *
      (M ^ 2 * ((ρ * (r - a)) * c 0 r ^ 2) + (2 * M) * R r)) ≤ _
    rw [intervalIntegral.integral_add (hI₀.const_mul 4)
        (((hI₁.const_mul (M ^ 2)).add (hI₂.const_mul (2 * M))).const_mul (k : ℝ)),
      intervalIntegral.integral_const_mul 4 (c 0),
      intervalIntegral.integral_const_mul (k : ℝ) (fun r =>
        M ^ 2 * ((ρ * (r - a)) * c 0 r ^ 2) + (2 * M) * R r),
      intervalIntegral.integral_add (hI₁.const_mul (M ^ 2)) (hI₂.const_mul (2 * M)),
      intervalIntegral.integral_const_mul (M ^ 2) (fun r => (ρ * (r - a)) * c 0 r ^ 2),
      intervalIntegral.integral_const_mul (2 * M) R]
    have hzero : 4 * (∫ r in a..t, c 0 r) = 8 * I / scl := by
      change 4 * (∫ r in a..t, (2 / scl) * scalarWordCurvatureSup S act B 0 r) = _
      rw [intervalIntegral.integral_const_mul]
      change 4 * ((2 / scl) * I) = _
      ring
    rw [hzero]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg k))
    · exact mul_le_of_le_one_right (sq_nonneg _) hSq
    · exact mul_le_mul_of_nonneg_left hR (by dsimp [M]; positivity)
  have hzero (z : Torus2) : P a z = ‖q a z - p a z‖ ^ 2 + scl ^ 2 * ‖p a z‖ ^ 2 := by
    unfold P terminalWordEnergySum
    rw [sub_self, mul_zero, Finset.sum_eq_single 0]
    · simp [e, d, v, covariantWordEnergy, covariantDerivativeWords, covariantDerivativeWord,
        norm_smul, Real.norm_eq_abs, abs_of_pos hpos, mul_pow]
    · intro j _ hj; rw [zero_pow hj, zero_mul]
    · simp
  have hsingle := terminalWordEnergySum_single (e := e) (k := k)
    (mul_nonneg hρ.le (sub_nonneg.2 hat.le)) le_rfl x (fun j => heNonneg j t x)
  have hflat := (hsingle.trans (terminalWord_flat_comparison hat hP hα hde x))
  simp only [hzero] at hflat
  refine ⟨hN, hI, ?_⟩
  rw [← curvatureDifferencePair_energy_const_smul act₁ (B t) hpos.le (p t) k x]
  refine hflat.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hInt) ?_)
  exact integral_nonneg fun z => mul_nonneg (torusHeatKernel_pos (sub_pos.mpr hat) _).le
    (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))

/-- Internal (B2). TeX L4492–4599 (`prop:covariant-heat-equation-with-curvature-higher-regularity`),
pointwise form. Pair energy of `d = q − p` and `scl · p` on `[a, t]`, compared with the flat
heat flow of its initial slice. `p` solves the componentwise one-form equation, `q` the
curvature equation. -/
theorem exists_pairWordEnergy_curvatureDifference_le_flat
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s a t T : ℝ}, 0 < s → s < a → a < t → t ≤ T →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {p q : ℝ → Torus2 → OneFormVal E},
        IsClassicalSolOn (fun r => covLap (oneFormAct act) (B r)) (Icc a t) p →
        IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc a t) q →
      ∀ {scl : ℝ}, 0 < scl → scl ≤ 1 → ∀ x : Torus2,
        let N := scalarTerminalWordCurvatureControl S act B s t (k + 1)
        let I := ∫ r in a..t, scalarWordCurvatureSup S act B 0 r
        (t - a) ^ k *
            (covariantWordEnergy (oneFormAct act) (B t) (fun z => q t z - p t z) k x +
              scl ^ 2 * covariantWordEnergy (oneFormAct act) (B t) (p t) k x) ≤
          C * (1 + N / scl) ^ (2 * k) * Real.exp (C * I / scl) *
            ∫ z, torusHeatKernel (t - a) (x - z) *
              (‖q a z - p a z‖ ^ 2 + scl ^ 2 * ‖p a z‖ ^ 2) := by
  let K := ((k : ℝ) + 1) * 4
  let D := terminalWordRateBudget k
  let C := max 8 (K ^ k * Real.exp D)
  have hC₈ : 8 ≤ C := le_max_left _ _
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) hC₈
  refine ⟨C, hC, ?_⟩
  intro s a t T hs hsa hat ht B hB p q hp hq scl hpos hle x N I
  let ρ := (1 + (2 / scl) * N)⁻¹ ^ 2 / ((k : ℝ) + 1)
  let A := ((k : ℝ) + 1) * (1 + (2 / scl) * N) ^ 2
  let U := covariantWordEnergy (oneFormAct act) (B t) (fun z => q t z - p t z) k x +
    scl ^ 2 * covariantWordEnergy (oneFormAct act) (B t) (p t) k x
  let H := ∫ z, torusHeatKernel (t - a) (x - z) *
    (‖q a z - p a z‖ ^ 2 + scl ^ 2 * ‖p a z‖ ^ 2)
  obtain ⟨hN, hI, hbound⟩ : 0 ≤ N ∧ 0 ≤ I ∧
      (ρ * (t - a)) ^ k * U ≤ Real.exp (8 * I / scl + D) * H :=
    curvatureDifferencePair_weighted_le_flat S act hLie hSkew hs hsa hat ht hB hp hq hpos hle k x
  have ha : 0 ≤ A := by dsimp only [A]; positivity
  have hb : 0 < 1 + (2 / scl) * N := by positivity
  have hAρ : A * ρ = 1 := by
    dsimp only [A, ρ]
    field_simp [hb.ne', show ((k : ℝ) + 1) ≠ 0 by positivity]
  have hscaled : A ^ k ≤ K ^ k * (1 + N / scl) ^ (2 * k) := by
    have h₁ : 1 + (2 / scl) * N ≤ 2 * (1 + N / scl) := by
      have heq : 2 * (1 + N / scl) = 1 + (2 / scl) * N + 1 := by ring
      rw [heq]
      exact le_add_of_nonneg_right zero_le_one
    have h₂ : A ≤ K * (1 + N / scl) ^ 2 := calc
      _ ≤ ((k : ℝ) + 1) * (2 * (1 + N / scl)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le h₁ 2) (by positivity)
      _ = _ := by dsimp only [K]; ring
    simpa only [mul_pow, ← pow_mul] using pow_le_pow_left₀ ha h₂ k
  have hH : 0 ≤ H := integral_nonneg fun z =>
    mul_nonneg (torusHeatKernel_pos (sub_pos.mpr hat) _).le
      (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hexp : Real.exp (8 * I / scl) ≤ Real.exp (C * I / scl) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC₈ hI) hpos.le)
  change (t - a) ^ k * U ≤ C * (1 + N / scl) ^ (2 * k) * Real.exp (C * I / scl) * H
  calc
    _ = A ^ k * ((ρ * (t - a)) ^ k * U) := by
      rw [← mul_assoc, ← mul_pow, ← mul_assoc, hAρ, one_mul]
    _ ≤ A ^ k * (Real.exp (8 * I / scl + D) * H) :=
      mul_le_mul_of_nonneg_left hbound (pow_nonneg ha _)
    _ ≤ (K ^ k * (1 + N / scl) ^ (2 * k)) * (Real.exp (8 * I / scl + D) * H) :=
      mul_le_mul_of_nonneg_right hscaled (mul_nonneg (Real.exp_nonneg _) hH)
    _ = (K ^ k * Real.exp D) * (1 + N / scl) ^ (2 * k) * Real.exp (8 * I / scl) * H := by
      rw [Real.exp_add]
      ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right 8 _) (by positivity))
          hexp (Real.exp_nonneg _) (by positivity)) hH

end YangMillsGlobal.Proofs

end
