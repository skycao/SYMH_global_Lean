/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Heat.BackwardKernelEquation
public import YangMillsGlobal.Heat.CurvaturePotentialWordLeibniz
public import YangMillsGlobal.Heat.IteratedCovariantKernelComparison
public import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import YangMillsGlobal.Heat.CurvatureGradientLocalization
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.Monotonicity
import YangMillsGlobal.Heat.ScalarTerminalCurvatureControl
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.FlatHeat.Fourier
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantDuhamel
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantLateHessian
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Higher curvature kernel comparison

Time-weighted terminal word energies for the curvature-coupled heat equation and their
Gaussian bounds, following TeX L4350–4358 and L4530–4593.

At positive order the preceding dissipation absorbs the same-order curvature work by Young's
inequality. Scaling the time weights by the curvature norm then bounds the integrated residual
rates by constants of the order. The zeroth-order curvature rate supplies the Gronwall factor.
The terminal word bound extends to smooth closed source traces at time zero (TeX L4350–4354
and L4859).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private noncomputable abbrev curvedWordLift {W : Type*} (u : ℝ → Torus2 → W)
    (p : ℝ × (Fin 2 → ℝ)) : W := u p.1 (torusProj p.2)

private theorem terminalWord_sum_bound {W : Type*} (L : List W) (f : W → ℝ) (b : ℝ)
    (h : ∀ w ∈ L, f w ≤ b) : (L.map f).sum ≤ (L.length : ℝ) * b := by
  induction L with
  | nil => simp
  | cons w L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [h w List.mem_cons_self,
      ih (fun v hv => h v (List.mem_cons_of_mem w hv))]

private theorem terminalWord_sum_cons {W : Type*} [AddMonoid W]
    (L : List (List (Fin 2))) (f : List (Fin 2) → W) :
    ((L.flatMap (fun w => [0 :: w, 1 :: w])).map f).sum =
      (L.map (fun w => f (0 :: w) + f (1 :: w))).sum := by
  induction L with
  | nil => rfl
  | cons w L ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, add_zero, ih]

private theorem terminalWord_count (j : ℕ) : (covariantDerivativeWords j).length = 2 ^ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [covariantDerivativeWords, List.length_flatMap]
    simp [ih, pow_succ, Nat.mul_comm]

private theorem terminalWord_bilinear_norm_le (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ X u, ‖act X u‖ ≤ C * ‖X‖ * ‖u‖) :
    ‖act.toContinuousBilinearMap‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun X => ?_
  exact ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (norm_nonneg _)) (h X)

private theorem norm_oneFormAct_apply_le (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (X : 𝔤) (u : OneFormVal E) :
    ‖oneFormAct act X u‖ ≤ ‖act.toContinuousBilinearMap‖ * ‖X‖ * ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow, oneFormAct_apply_apply]
  exact pow_le_pow_left₀ (norm_nonneg _) (act.toContinuousBilinearMap.le_opNorm₂ X (u i)) 2

/-- Internal (bound on commutator and curvature potential work for terminal words). -/
theorem curvedWord_forcingWork_le (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (A : Torus2 → OneFormVal 𝔤) (u : Torus2 → OneFormVal E)
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    (hu : ContDiff ℝ (⊤ : ℕ∞) (u ∘ torusProj)) (j : ℕ) (x : Torus2) :
    let act₁ := oneFormAct act
    let X (i : ℕ) := Real.sqrt (covariantWordEnergy act₁ A u i x)
    let c (i : ℕ) := scalarWordCurvatureRate S act A i x
    covariantWordForcingWork S act₁ A u j x +
        ((covariantDerivativeWords j).map fun w =>
          inner ℝ (covariantDerivativeWord act₁ A u w x)
            (curvaturePotentialWordForcing S act A u w x)).sum ≤
      (2 * (4 : ℝ) ^ j) * ∑ i ∈ Finset.range (j + 1), c i * X j * X (j - i) := by
  intro act₁ X c
  have hc (i : ℕ) : 0 ≤ c i := by dsimp [c, scalarWordCurvatureRate]; positivity
  let M := ∑ i ∈ Finset.range (j + 1), c i * X j * X (j - i)
  have hcomm : covariantWordForcingWork S act₁ A u j x ≤ (4 : ℝ) ^ j * M := by
    refine (covariantWordForcingWork_le S act₁ A u j x).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (Finset.sum_le_sum fun i _ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ j))
        (fun i _ _ => mul_nonneg (mul_nonneg (hc i) (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)))
    apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
    unfold scalarWordCurvatureRate
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (terminalWord_bilinear_norm_le act₁ (ContinuousLinearMap.opNorm_nonneg _)
          (norm_oneFormAct_apply_le act))
        (by norm_num))
      (Real.sqrt_nonneg _)
  have hword (w : List (Fin 2)) (hw : w ∈ covariantDerivativeWords j) :
      inner ℝ (covariantDerivativeWord act₁ A u w x)
        (curvaturePotentialWordForcing S act A u w x) ≤ (2 : ℝ) ^ j * M := by
    have hlen := mem_covariantDerivativeWords_iff.mp hw
    have hW := norm_covariantDerivativeWord_curvatureHeatPotential_le S act hLie hA hu w x
    rw [covariantDerivativeWord_curvatureHeatPotential_eq S act hLie hA hu, hlen] at hW
    have hU := Real.le_sqrt_of_sq_le (norm_sq_covariantDerivativeWord_le_energy act₁ A u x w)
    rw [hlen] at hU
    refine (real_inner_le_norm _ _).trans
      ((mul_le_mul hU hW (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
    change X j * ((2 : ℝ) ^ j * (∑ i ∈ _, c i * X (j - i))) = _
    dsimp only [M]
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hpot := terminalWord_sum_bound (covariantDerivativeWords j) _ _ hword
  rw [terminalWord_count, Nat.cast_pow, Nat.cast_ofNat] at hpot
  calc _ ≤ (4 : ℝ) ^ j * M + (2 : ℝ) ^ j * ((2 : ℝ) ^ j * M) := add_le_add hcomm hpot
    _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num; ring

private theorem terminalWord_contDiff_partial {f : Torus2 → ℝ}
    (hf : ContDiff ℝ 2 (f ∘ torusProj)) (j : Fin 2) :
    ContDiff ℝ 1 (torusPartial j f ∘ torusProj) := by
  rw [show (torusPartial j f ∘ torusProj) =
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) ∘ fderiv ℝ (f ∘ torusProj) from
    funext (fun y => torusPartial_torusProj (hf.differentiable (by simp) y) j)]
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).contDiff.comp
    (hf.fderiv_right (m := 1) (by norm_num))

private theorem terminalWord_flatLap_add {f g : Torus2 → ℝ}
    (hf : ContDiff ℝ 2 (f ∘ torusProj)) (hg : ContDiff ℝ 2 (g ∘ torusProj)) (x : Torus2) :
    flatLap (fun z => f z + g z) x = flatLap f x + flatLap g x := by
  unfold flatLap
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := torusPartial_add_lift (hf.differentiable (by simp)) (hg.differentiable (by simp)) j
  change torusPartial j (torusPartial j (f + g)) x = _
  rw [funext h]
  exact torusPartial_add_lift ((terminalWord_contDiff_partial hf j).differentiable (by simp))
    ((terminalWord_contDiff_partial hg j).differentiable (by simp)) j x

private theorem terminalWord_flatLap_mul (c : ℝ) (f : Torus2 → ℝ) (x : Torus2) :
    flatLap (fun y => c * f y) x = c * flatLap f x := by
  have h (j : Fin 2) (g : Torus2 → ℝ) :
      torusPartial j (fun y => c * g y) = fun y => c * torusPartial j g y :=
    funext fun _ => deriv_const_mul_field c
  unfold flatLap
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by rw [h j f, h j (torusPartial j f)])

/-- Internal (time derivative of the sum of word energies). -/
theorem terminalWord_energy_sum_deriv {W : Type*} (L : List W)
    (f : W → ℝ → Torus2 → ℝ) (G H : W → ℝ) (r : ℝ) (x : Torus2)
    (hf : ∀ w, ContDiff ℝ 2 (f w r ∘ torusProj))
    (hd : ∀ w, HasDerivAt (fun t => f w t x) (flatLap (f w r) x + 2 * G w - 2 * H w) r) :
    HasDerivAt (fun t => (L.map (fun w => f w t x)).sum)
      (flatLap (fun z => (L.map (fun w => f w r z)).sum) x +
        2 * (L.map G).sum - 2 * (L.map H).sum) r := by
  have hSmooth (L' : List W) :
      ContDiff ℝ 2 ((fun z => (L'.map (fun w => f w r z)).sum) ∘ torusProj) := by
    induction L' with
    | nil => exact contDiff_const
    | cons w L' ih => exact (hf w).add ih
  induction L with
  | nil =>
    simpa [flatLap, torusPartial] using (hasDerivAt_const r (c := (0 : ℝ)))
  | cons w L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [terminalWord_flatLap_add (hf w) (hSmooth L)]
    exact ((hd w).add ih).congr_deriv (by ring)

/-- Internal (smoothness of a terminal word energy on a closed slab). -/
theorem contDiffOn_terminalWord_energy (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → E}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (j : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) =>
      covariantWordEnergy act (B p.1) (u p.1) j (torusProj p.2))
      (Icc a b ×ˢ univ) := by
  unfold covariantWordEnergy
  generalize covariantDerivativeWords j = L
  induction L with
  | nil => exact contDiffOn_const
  | cons w L ih =>
    exact ((contDiffOn_covariantDerivativeWord act hab hB hu w).norm_sq (𝕜 := ℝ)).add ih

private theorem terminalWord_energy_deriv (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u : ℝ → Torus2 → OneFormVal E}
    (hu : IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc a b) u)
    {r : ℝ} (hr : r ∈ Ioo a b) (x : Torus2) (j : ℕ) :
    let act₁ := oneFormAct act
    let Q (i : ℕ) (v : ℝ) := covariantWordEnergy act₁ (B v) (u v) i
    let W := covariantWordForcingWork S act₁ (B r) (u r) j x +
      ((covariantDerivativeWords j).map fun w =>
        inner ℝ (covariantDerivativeWord act₁ (B r) (u r) w x)
          (curvaturePotentialWordForcing S act (B r) (u r) w x)).sum
    HasDerivAt (fun v => Q j v x) (flatLap (Q j r) x + 2 * W - 2 * Q (j + 1) r x) r := by
  intro act₁ Q W
  let U (w : List (Fin 2)) (t : ℝ) := covariantDerivativeWord act₁ (B t) (u t) w
  let F (w : List (Fin 2)) := scalarHeatWordForcing S act₁ (B r) (u r) w x
  let G (w : List (Fin 2)) := curvaturePotentialWordForcing S act (B r) (u r) w x
  let H (w : List (Fin 2)) := ∑ i : Fin 2, ‖U (i :: w) r x‖ ^ 2
  have hBs : ContDiffOn ℝ (⊤ : ℕ∞) (curvedWordLift B) (Icc a b ×ˢ univ) :=
    hB.1.mono (fun _ hp => ⟨⟨ha.trans_le hp.1.1, hp.1.2.trans hb⟩, hp.2⟩)
  have hr' := Ioo_subset_Icc_self hr
  have hA := contDiff_torusLift_slice (f := B) hBs hr'
  have hu' := contDiff_torusLift_slice (f := u) hu.1 hr'
  have hU (w : List (Fin 2)) : ContDiff ℝ 2 (U w r ∘ torusProj) :=
    (contDiff_torusLift_slice (f := U w) (contDiffOn_covariantDerivativeWord act₁ hab hBs hu.1 w)
      hr').of_le (by simp)
  have hd (w : List (Fin 2)) : HasDerivAt (fun t => ‖U w t x‖ ^ 2)
      (flatLap (fun z => ‖U w r z‖ ^ 2) x + 2 * inner ℝ (U w r x) (F w + G w) - 2 * H w) r := by
    have hP := hasDerivAt_covariantDerivativeWord_covLapCurv_evolution_of_isYMFlowOn
      S act hLie ha hab hb hB hu w hr x
    rw [covariantDerivativeWord_curvatureHeatPotential_eq S act hLie hA hu'] at hP
    have h := hasDerivAt_norm_sq_covHeat_of_skew act₁ (oneFormAct_skew act hSkew)
      (hA.of_le (by simp)) (hU w) x hP
    rw [add_sub_cancel_left] at h
    exact h
  have hH : Q (j + 1) r x = ((covariantDerivativeWords j).map H).sum := by
    simp only [Q, covariantWordEnergy, covariantDerivativeWords, terminalWord_sum_cons, H,
      Fin.sum_univ_two, U]
  have hW : ((covariantDerivativeWords j).map fun w => inner ℝ (U w r x) (F w + G w)).sum = W := by
    simp only [W, covariantWordForcingWork, inner_add_right, List.sum_map_add, U, F, G]
  rw [← hW, hH]
  exact terminalWord_energy_sum_deriv (covariantDerivativeWords j)
    (fun w t z => ‖U w t z‖ ^ 2) _ H r x (fun w => (hU w).norm_sq (𝕜 := ℝ)) hd

/-- Internal (time-weighted sum of terminal word energies through order `k`). -/
@[expose] noncomputable def terminalWordEnergySum (e : ℕ → ℝ → Torus2 → ℝ)
    (a ρ : ℝ) (k : ℕ) (r : ℝ) (x : Torus2) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (ρ * (r - a)) ^ j * e j r x

/-- Internal (nonnegativity of the weighted terminal energy sum). -/
theorem terminalWordEnergySum_nonneg {e : ℕ → ℝ → Torus2 → ℝ} {a ρ r : ℝ}
    (hη : 0 ≤ ρ * (r - a)) (k : ℕ) (x : Torus2) (he : ∀ j, 0 ≤ e j r x) :
    0 ≤ terminalWordEnergySum e a ρ k r x :=
  Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg hη _) (he j)

/-- Internal (bound on a single weighted energy by the sum). -/
theorem terminalWordEnergySum_single {e : ℕ → ℝ → Torus2 → ℝ} {a ρ r : ℝ}
    (hη : 0 ≤ ρ * (r - a)) {j k : ℕ} (hj : j ≤ k) (x : Torus2) (he : ∀ l, 0 ≤ e l r x) :
    (ρ * (r - a)) ^ j * e j r x ≤ terminalWordEnergySum e a ρ k r x :=
  Finset.single_le_sum (f := fun l => (ρ * (r - a)) ^ l * e l r x)
    (fun l _ => mul_nonneg (pow_nonneg hη _) (he l)) (Finset.mem_range_succ_iff.mpr hj)

private theorem terminalWord_weighted_cross_le {η P : ℝ} (hη : 0 ≤ η) {e : ℕ → ℝ}
    (he : ∀ l, 0 ≤ e l) {i j : ℕ} (hi : i ≤ j)
    (ha : η ^ j * e j ≤ P) (hb : η ^ (j - i) * e (j - i) ≤ P) :
    η ^ j * Real.sqrt (e j) * Real.sqrt (e (j - i)) ≤ Real.sqrt η ^ i * P := by
  let σ := Real.sqrt η
  let X (l : ℕ) := σ ^ l * Real.sqrt (e l)
  have hσ : σ ^ 2 = η := Real.sq_sqrt hη
  have hX (l : ℕ) : X l ^ 2 = η ^ l * e l := by
    dsimp only [X]
    rw [mul_pow, ← pow_mul, Nat.mul_comm l 2, pow_mul, hσ, Real.sq_sqrt (he l)]
  have hprod : X j * X (j - i) ≤ P := by
    rw [← hX] at ha hb
    nlinarith only [ha, hb, sq_nonneg (X j - X (j - i))]
  calc
    _ = σ ^ i * (X j * X (j - i)) := by
      calc
        _ = (σ ^ j * σ ^ j) * Real.sqrt (e j) * Real.sqrt (e (j - i)) := by
          rw [← pow_two, ← pow_mul, Nat.mul_comm j 2, pow_mul, hσ]
        _ = (σ ^ (i + (j - i))) * σ ^ j * Real.sqrt (e j) * Real.sqrt (e (j - i)) := by
          rw [Nat.add_sub_of_le hi]
        _ = _ := by rw [pow_add]; dsimp only [X]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod (pow_nonneg (Real.sqrt_nonneg _) _)

/-- Internal (differential inequality for the time-weighted terminal energy). -/
theorem terminalWord_weighted_differential_le {a r ρ : ℝ} (har : a < r)
    {k : ℕ} (hρ : 0 ≤ ρ) (hρk : (k : ℝ) * ρ ≤ 1)
    (e : ℕ → ℝ → Torus2 → ℝ) (W c : ℕ → ℝ) {x : Torus2}
    (he : ∀ j, 0 ≤ e j r x) (hc : ∀ i, 0 ≤ c i)
    (hsmooth : ∀ j, ContDiff ℝ 2 (e j r ∘ torusProj))
    (hd : ∀ j, HasDerivAt (fun v => e j v x)
      (flatLap (e j r) x + 2 * W j - 2 * e (j + 1) r x) r)
    (hW : ∀ j, W j ≤ (2 * (4 : ℝ) ^ j) * ∑ i ∈ Finset.range (j + 1),
      c i * Real.sqrt (e j r x) * Real.sqrt (e (j - i) r x)) :
    let η := ρ * (r - a)
    let M := 2 * (4 : ℝ) ^ k
    let R := ∑ i ∈ Finset.Ico 1 (k + 1), Real.sqrt η ^ i * c i
    let P := terminalWordEnergySum e a ρ k
    ∃ d, HasDerivAt (fun v => P v x) d r ∧
      d - flatLap (P r) x ≤ (4 * c 0 + (k : ℝ) * (M ^ 2 * η * c 0 ^ 2 + 2 * M * R)) * P r x := by
  intro η M R P
  have hη : 0 ≤ η := mul_nonneg hρ (sub_nonneg.mpr har.le)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hterm (j : ℕ) (hj : j ≤ k) : η ^ j * e j r x ≤ P r x :=
    terminalWordEnergySum_single hη hj x he
  have hC (l : ℕ) (hl : l + 1 ≤ k) :
      2 * (η ^ (l + 1) * W (l + 1)) ≤ η ^ l * e (l + 1) r x +
        (M ^ 2 * η * c 0 ^ 2 + 2 * M * R) * P r x := by
    let j := l + 1
    let X (i : ℕ) := Real.sqrt (e i r x)
    have hM' : 2 * (4 : ℝ) ^ j ≤ M := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hl) zero_le_two
    have hle (i : ℕ) : 0 ≤ c i * X j * X (j - i) :=
      mul_nonneg (mul_nonneg (hc i) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have hW' : W j ≤ M * (c 0 * e j r x +
        ∑ i ∈ Finset.Ico 1 (j + 1), c i * X j * X (j - i)) := by
      refine (hW j).trans ((mul_le_mul_of_nonneg_right hM'
        (Finset.sum_nonneg fun i _ => hle i)).trans_eq ?_)
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ j), Nat.sub_zero]
      have hX : X j * X j = e j r x := Real.mul_self_sqrt (he j)
      simp only [mul_assoc, hX]
    have hRest : η ^ j * (∑ i ∈ Finset.Ico 1 (j + 1), c i * X j * X (j - i)) ≤ R * P r x := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine (Finset.sum_le_sum fun i hi => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl (by omega))
          fun i _ _ => mul_nonneg (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (hc i))
            (terminalWordEnergySum_nonneg hη k x he))
      have hij : i ≤ j := by have := (Finset.mem_Ico.mp hi).2; omega
      have h := terminalWord_weighted_cross_le hη he hij (hterm j hl) (hterm (j - i) (by omega))
      calc _ = c i * (η ^ j * X j * X (j - i)) := by ring
        _ ≤ c i * (Real.sqrt η ^ i * P r x) := mul_le_mul_of_nonneg_left h (hc i)
        _ = _ := by ring
    -- The two terms here use the dissipation at the preceding order and the scaled L² rate.
    have hYoung : 2 * M * c 0 * (η ^ j * e j r x) ≤
        η ^ l * e j r x + (M ^ 2 * η * c 0 ^ 2) * (η ^ j * e j r x) := by
      dsimp only [j]
      rw [pow_succ η l]
      nlinarith only [mul_nonneg (sq_nonneg (1 - M * c 0 * η))
        (mul_nonneg (pow_nonneg hη l) (he (l + 1)))]
    have hSame := hYoung.trans (add_le_add (le_refl (η ^ l * e j r x))
      (mul_le_mul_of_nonneg_left (hterm j hl)
        (mul_nonneg (mul_nonneg (sq_nonneg M) hη) (sq_nonneg (c 0)))))
    have hL := mul_le_mul_of_nonneg_left hW' (mul_nonneg zero_le_two (pow_nonneg hη j))
    have hR := mul_le_mul_of_nonneg_left hRest (mul_nonneg zero_le_two hM)
    change 2 * (η ^ j * W j) ≤ _
    linarith only [hL, hSame, hR]
  have hSmooth (j : ℕ) : ContDiff ℝ 2 (terminalWordEnergySum e a ρ j r ∘ torusProj) := by
    change ContDiff ℝ 2 (fun z => ∑ i ∈ Finset.range (j + 1), η ^ i * e i r (torusProj z))
    exact ContDiff.sum fun i _ => contDiff_const.mul (hsmooth i)
  have hInd (j : ℕ) (hj : j ≤ k) :
      ∃ d, HasDerivAt (fun v => terminalWordEnergySum e a ρ j v x) d r ∧
        d ≤ flatLap (terminalWordEnergySum e a ρ j r) x + 4 * c 0 * e 0 r x +
          (j : ℝ) * (M ^ 2 * η * c 0 ^ 2 + 2 * M * R) * P r x - 2 * η ^ j * e (j + 1) r x := by
    induction j with
    | zero =>
      have hzero : terminalWordEnergySum e a ρ 0 = e 0 := by
        funext v z; simp [terminalWordEnergySum]
      rw [hzero]
      refine ⟨_, hd 0, ?_⟩
      have hW₀ := hW 0
      simp only [Nat.zero_add, pow_zero, mul_one, Finset.sum_range_one, Nat.zero_sub, mul_assoc,
        Real.mul_self_sqrt (he 0)] at hW₀
      simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, mul_one]
      linarith only [hW₀]
    | succ j ih =>
      obtain ⟨d, hdj, hbound⟩ := ih (Nat.le_of_succ_le hj)
      have hwt : HasDerivAt (fun v => (ρ * (v - a)) ^ (j + 1))
          ((j + 1 : ℕ) * η ^ j * ρ) r := by
        have h := ((((hasDerivAt_id r).sub_const a).const_mul ρ).pow (j + 1))
        change HasDerivAt (fun v => (ρ * (v - a)) ^ (j + 1)) _ r at h
        simpa only [Nat.add_sub_cancel, mul_one, η, id] using h
      have hPsplit : ∀ v z, terminalWordEnergySum e a ρ (j + 1) v z =
          terminalWordEnergySum e a ρ j v z + (ρ * (v - a)) ^ (j + 1) * e (j + 1) v z := by
        intro v z; exact Finset.sum_range_succ _ (j + 1)
      have hDiff := hdj.add (hwt.mul (hd (j + 1)))
      simp only [Pi.add_def, Pi.mul_def] at hDiff
      rw [show (fun v => terminalWordEnergySum e a ρ j v x +
        (ρ * (v - a)) ^ (j + 1) * e (j + 1) v x) = _ from funext fun v => (hPsplit v x).symm]
        at hDiff
      refine ⟨_, hDiff, ?_⟩
      rw [funext (hPsplit r), terminalWord_flatLap_add (hSmooth j)
        (contDiff_const.mul (hsmooth (j + 1))), terminalWord_flatLap_mul]
      have hjρ : ((j + 1 : ℕ) : ℝ) * ρ ≤ 1 :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hρ).trans hρk
      have hDerBound : ((j + 1 : ℕ) : ℝ) * η ^ j * ρ * e (j + 1) r x ≤
          η ^ j * e (j + 1) r x := by
        calc _ = (((j + 1 : ℕ) : ℝ) * ρ) * (η ^ j * e (j + 1) r x) := by ring
          _ ≤ _ := mul_le_of_le_one_left (mul_nonneg (pow_nonneg hη _) (he _)) hjρ
      have hwork := hC j hj
      change d + (((j + 1 : ℕ) : ℝ) * η ^ j * ρ * e (j + 1) r x +
          η ^ (j + 1) * _) ≤ _
      push_cast at hDerBound ⊢
      linarith only [hbound, hDerBound, hwork]
  obtain ⟨d, hD, hbound⟩ := hInd k le_rfl
  refine ⟨d, hD, ?_⟩
  have h0 := mul_le_mul_of_nonneg_left (hterm 0 (Nat.zero_le k))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (hc 0))
  rw [pow_zero, one_mul] at h0
  have hD₀ := mul_nonneg (mul_nonneg zero_le_two (pow_nonneg hη k)) (he (k + 1))
  change d - flatLap (terminalWordEnergySum e a ρ k r) x ≤ _
  linarith only [hbound, h0, hD₀]

private theorem terminalWord_continuous_timeDeriv {a b : ℝ} (hab : a < b)
    {f : ℝ → Torus2 → ℝ}
    (hf : ContDiffOn ℝ 1 (curvedWordLift f) (Icc a b ×ˢ univ)) :
    Continuous (fun q : Icc a b × Torus2 => derivWithin (fun r => f r q.2) (Icc a b) q.1) := by
  apply continuous_torusLift_slab
    (f := fun t x => derivWithin (fun r => f r x) (Icc a b) t)
  let D := Icc a b ×ˢ (univ : Set (Fin 2 → ℝ))
  let e : ℝ × (Fin 2 → ℝ) := (1, 0)
  have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have hdf := (hf.fderivWithin hD (m := 0) (by simp)).continuousOn
  refine ((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp_continuousOn hdf).congr ?_
  intro p hp
  have hline : HasDerivAt (fun r : ℝ => (r, p.2)) e p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hmaps : MapsTo (fun r : ℝ => (r, p.2)) (Icc a b) D := fun _ h => ⟨h, mem_univ _⟩
  exact ((hf.differentiableOn (by simp) p hp).hasFDerivWithinAt.comp_hasDerivWithinAt
    p.1 hline.hasDerivWithinAt hmaps).derivWithin (uniqueDiffOn_Icc hab _ hp.1)

private theorem terminalWord_row_integral_deriv {a b : ℝ} {f df : ℝ → Torus2 → ℝ}
    (hf : Continuous (fun q : Icc a b × Torus2 => f q.1 q.2))
    (hdf : Continuous (fun q : Icc a b × Torus2 => df q.1 q.2))
    (hd : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => f s x) (df t x) t)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => ∫ x, f s x) (∫ x, df t x) t := by
  let I := Icc a b
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have hcont (g : ℝ → Torus2 → ℝ) (hg : Continuous (fun q : I × Torus2 => g q.1 q.2))
      (s : ℝ) (hs : s ∈ I) : Continuous (g s) :=
    hg.comp (continuous_const (y := (⟨s, hs⟩ : I)) |>.prodMk continuous_id)
  obtain ⟨L, hL⟩ := isCompact_univ.bddAbove_image hdf.norm.continuousOn
  have hneigh : ∀ᶠ s in 𝓝 t, s ∈ Ioo a b := Ioo_mem_nhds ht.1 ht.2
  have htI : t ∈ I := Ioo_subset_Icc_self ht
  have hm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (f s) (volume : Measure Torus2) :=
    hneigh.mono fun s hs => (hcont f hf s (Ioo_subset_Icc_self hs)).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hneigh hm
    ((hcont f hf t htI).integrable_of_hasCompactSupport (.of_compactSpace _))
    (hcont df hdf t htI).aestronglyMeasurable
    (Eventually.of_forall fun x s hs =>
      hL ⟨(⟨s, Ioo_subset_Icc_self hs⟩, x), mem_univ _, rfl⟩)
    (integrable_const L) (Eventually.of_forall fun x s hs => hd s hs x)).2

/-- Internal (flat heat comparison for a scalar subsolution with a time-dependent rate). -/
theorem terminalWord_flat_comparison {a b : ℝ} (hab : a < b) {P : ℝ → Torus2 → ℝ}
    (hP : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => P p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) {α : ℝ → ℝ}
    (hα : ContinuousOn α (Icc a b))
    (hsub : ∀ r ∈ Ioo a b, ∀ y, ∃ d, HasDerivAt (fun t => P t y) d r ∧
      d - flatLap (P r) y ≤ α r * P r y) (x : Torus2) :
    P b x ≤ Real.exp (∫ r in a..b, α r) *
      (∫ y, torusHeatKernel (b - a) (x - y) * P a y) := by
  let I := Icc a b
  let c : C(I, ℝ) := ⟨fun r => α r, continuousOn_iff_continuous_domRestrict.mp hα⟩
  let β := IccExtend hab.le c
  have hβ : Continuous β := c.continuous.Icc_extend'
  have hβeq (r : ℝ) (hr : r ∈ I) : β r = α r := IccExtend_of_mem hab.le c hr
  let μ (r : ℝ) := Real.exp (-(∫ v in a..r, β v))
  have hμ : Continuous μ := Real.continuous_exp.comp
    (intervalIntegral.continuous_primitive (μ := volume) (fun u v => hβ.intervalIntegrable u v)
      a).neg
  have hμd (r : ℝ) : HasDerivAt μ (-β r * μ r) r := by
    have h := (intervalIntegral.integral_hasDerivAt_right (hβ.intervalIntegrable a r)
      hβ.aestronglyMeasurable.stronglyMeasurableAtFilter hβ.continuousAt).neg.exp
    simpa only [μ, Pi.neg_apply, mul_comm] using h
  have htest (ε : ℝ) (hε : 0 < ε) :
      (∫ y, torusHeatKernel ε (x - y) * P b y) ≤ Real.exp (∫ r in a..b, α r) *
        (∫ y, torusHeatKernel (ε + (b - a)) (x - y) * P a y) := by
    let K (r : ℝ) (y : Torus2) := torusHeatKernel (b + ε - r) (x - y)
    obtain ⟨hK, hKb, hKn⟩ := lateHeatRow_backwardWeight (a := a) (b := b) (τ := b + ε)
      (by linarith) x
    let F (r : ℝ) := ∫ y, K r y * P r y
    let Kt (r : ℝ) (y : Torus2) := derivWithin (fun v => K v y) I r
    let Pt (r : ℝ) (y : Torus2) := derivWithin (fun v => P v y) I r
    have hKc := continuous_torusLift_slab (f := K) hK.continuousOn
    have hPc := continuous_torusLift_slab (f := P) hP.continuousOn
    have hKtc := terminalWord_continuous_timeDeriv hab (f := K) (hK.of_le one_le_two)
    have hPtc := terminalWord_continuous_timeDeriv hab (f := P) (hP.of_le one_le_two)
    have hFc : ContinuousOn F I := by
      rw [continuousOn_iff_continuous_domRestrict]
      change Continuous (fun r : I => ∫ y, K r y * P r y)
      simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
        (μ := (volume : Measure Torus2)) (s := univ) (hKc.mul hPc) isCompact_univ
    have hFd (r : ℝ) (hr : r ∈ Ioo a b) :
        ∃ d, HasDerivAt F d r ∧ d ≤ α r * F r := by
      have hrI := Ioo_subset_Icc_self hr
      have hmem := uniqueDiffOn_Icc hab r hrI
      have hKder (y : Torus2) : HasDerivAt (fun v => K v y) (Kt r y) r := by
        unfold Kt K I
        rw [(hKb r hr y).hasDerivWithinAt.derivWithin hmem]
        exact hKb r hr y
      have hPder (y : Torus2) : HasDerivAt (fun v => P v y) (Pt r y) r ∧
          Pt r y - flatLap (P r) y ≤ α r * P r y := by
        obtain ⟨d, hd, hle⟩ := hsub r hr y
        unfold Pt I
        rw [hd.hasDerivWithinAt.derivWithin hmem]
        exact ⟨hd, hle⟩
      have hD := terminalWord_row_integral_deriv (f := fun v y => K v y * P v y)
        (df := fun v y => Kt v y * P v y + K v y * Pt v y) (hKc.mul hPc)
        ((hKtc.mul hPc).add (hKc.mul hPtc)) (fun v hv y => by
          obtain ⟨d, hd, _⟩ := hsub v hv y
          have hdiff := uniqueDiffOn_Icc hab v (Ioo_subset_Icc_self hv)
          have h := (hKb v hv y).mul hd
          simpa only [Kt, Pt, I, K, Pi.mul_def, (hKb v hv y).hasDerivWithinAt.derivWithin hdiff,
            hd.hasDerivWithinAt.derivWithin hdiff] using h) hr
      refine ⟨_, hD, ?_⟩
      have hslice (g : ℝ → Torus2 → ℝ) (hg : Continuous (fun q : I × Torus2 => g q.1 q.2)) :
          Continuous (g r) := hg.comp (continuous_const (y := (⟨r, hrI⟩ : I)) |>.prodMk
            continuous_id)
      have hPsp := contDiff_torusLift_slice (f := P) hP hrI
      have hKsp := contDiff_torusLift_slice (f := K) hK hrI
      have hLp : Continuous (flatLap (P r)) := by
        unfold flatLap
        exact continuous_finsetSum _ fun j _ => continuous_torusPartial
          (terminalWord_contDiff_partial hPsp j) j
      let LapTerm (y : Torus2) := K r y * flatLap (P r) y
      let kTerm (y : Torus2) := Kt r y * P r y
      have hLpc : Continuous LapTerm := (hslice K hKc).mul hLp
      have hkTc : Continuous kTerm := (hslice Kt hKtc).mul (hslice P hPc)
      have hαc : Continuous (fun y => α r * (K r y * P r y)) :=
        ((hslice K hKc).mul (hslice P hPc)).const_mul _
      have hIc (f : Torus2 → ℝ) (hf : Continuous f) : Integrable f volume :=
        hf.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hCancel : (∫ y, kTerm y) + ∫ y, LapTerm y = 0 := by
        have hk (y : Torus2) : Kt r y = -flatLap (K r) y := (hKder y).unique (hKb r hr y)
        simp only [kTerm, hk, neg_mul, integral_neg, LapTerm]
        rw [integral_flatLap_mul_eq_integral_mul_flatLap hKsp hPsp, neg_add_cancel]
      calc
        _ ≤ ∫ y, (kTerm y + LapTerm y) + α r * (K r y * P r y) := by
          refine integral_mono
            (hIc _ (hslice (fun v y => Kt v y * P v y + K v y * Pt v y)
              ((hKtc.mul hPc).add (hKc.mul hPtc))))
            (hIc _ ((hkTc.add hLpc).add hαc)) fun y => ?_
          have h := mul_le_mul_of_nonneg_left (hPder y).2 (hKn r hrI y)
          dsimp only [kTerm, LapTerm]
          linarith only [h]
        _ = _ := by
          rw [integral_add (hIc (fun y => kTerm y + LapTerm y) (hkTc.add hLpc)) (hIc _ hαc),
            integral_add (hIc _ hkTc) (hIc _ hLpc), hCancel, zero_add, integral_const_mul]
    have hmono : AntitoneOn (fun r => μ r * F r) I := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc a b) (hμ.continuousOn.mul hFc)
      · intro r hr
        rw [interior_Icc] at hr
        exact ((hμd r).mul (hFd r hr).choose_spec.1).differentiableAt.differentiableWithinAt
      · intro r hr
        rw [interior_Icc] at hr
        obtain ⟨d, hd, hle⟩ := hFd r hr
        rw [((hμd r).mul hd).deriv, hβeq r (Ioo_subset_Icc_self hr)]
        have h := mul_le_mul_of_nonneg_left hle (Real.exp_nonneg (-(∫ v in a..r, β v)))
        change _ + μ r * d ≤ _
        linarith only [h]
    have h := hmono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
    have hInt : (∫ r in a..b, β r) = ∫ r in a..b, α r :=
      intervalIntegral.integral_congr fun r hr => hβeq r (by rwa [uIcc_of_le hab.le] at hr)
    have hμa : μ a = 1 := by simp [μ]
    change μ b * F b ≤ μ a * F a at h
    rw [hμa, one_mul] at h
    change Real.exp (-(∫ r in a..b, β r)) * F b ≤ F a at h
    rw [hInt] at h
    have hh := mul_le_mul_of_nonneg_left h (Real.exp_nonneg (∫ r in a..b, α r))
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hh
    simpa only [F, K, show b + ε - b = ε by ring, show b + ε - a = ε + (b - a) by ring] using hh
  let f (r : ℝ) (hr : r ∈ I) : C(Torus2, ℝ) := ⟨P r,
    continuous_of_continuous_comp_torusProj (contDiff_torusLift_slice (f := P) hP hr).continuous⟩
  let fa := f a (left_mem_Icc.mpr hab.le)
  let fb := f b (right_mem_Icc.mpr hab.le)
  let H (g : C(Torus2, ℝ)) (r : ℝ) := flatHeatEvolution (Real.toNNReal r) g x
  have hH (g : C(Torus2, ℝ)) : Continuous (H g) :=
    (continuous_eval_const x).comp ((continuous_flatHeatEvolution g).comp continuous_real_toNNReal)
  have hEq (g : C(Torus2, ℝ)) (r : ℝ) (hr : 0 < r) :
      H g r = ∫ y, torusHeatKernel r (x - y) * g y := by
    have hr' : (0 : ℝ) < Real.toNNReal r := by rwa [Real.coe_toNNReal _ hr.le]
    simp only [H, flatHeatEvolution_apply_pos_kernel_sub hr', Real.coe_toNNReal _ hr.le,
      smul_eq_mul]
  have hB (ε : ℝ) (hε : 0 < ε) :
      H fb ε ≤ Real.exp (∫ r in a..b, α r) * H fa (ε + (b - a)) := by
    rw [hEq fb ε hε, hEq fa _ (by linarith)]
    exact htest ε hε
  have h := le_of_tendsto_of_tendsto ((hH fb).continuousAt (x := 0)).continuousWithinAt
    ((continuous_const.mul ((hH fa).comp (continuous_id.add continuous_const))).continuousAt
      (x := (0 : ℝ))).continuousWithinAt
    (eventually_mem_nhdsWithin.mono fun ε hε => hB ε hε :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), H fb ε ≤ Real.exp (∫ r in a..b, α r) * H fa (ε + (b - a)))
  change H fb 0 ≤ Real.exp (∫ r in a..b, α r) * H fa (0 + (b - a)) at h
  rw [zero_add, hEq fa _ (sub_pos.mpr hab)] at h
  simpa only [H, Real.toNNReal_zero, flatHeatEvolution_zero, ContinuousLinearMap.id_apply,
    fa, fb, f, ContinuousMap.coe_mk] using h

/-- Internal (continuity and pointwise domination of the spatial curvature rate supremum). -/
theorem terminalWord_curvature_profile (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {a b : ℝ} (hab : a < b)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (i : ℕ) :
    let c := scalarWordCurvatureSup S act B i
    ContinuousOn c (Icc a b) ∧
      ∀ r ∈ Icc a b, ∀ x, scalarWordCurvatureRate S act (B r) i x ≤ c r := by
  let F (r : ℝ) (x : Torus2) := curvature S (B r) x 0 1
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) (curvedWordLift F) (Icc a b ×ˢ univ) :=
    contDiffOn_curvature_torusLift S hab (m := (⊤ : ℕ∞)) (by simpa using hB) 0 1
  have hE := contDiffOn_terminalWord_energy S.bracket hab hB hF i
  let f (r : ℝ) := scalarWordCurvatureRate S act (B r) i
  have hf : ContinuousOn (curvedWordLift f) (Icc a b ×ˢ univ) :=
    continuousOn_const.mul hE.continuousOn.sqrt
  let C : C(Icc a b × Torus2, ℝ) := ⟨_, continuous_torusLift_slab (f := f) hf⟩
  have hnorm (r : Icc a b) : ‖C.curry r‖ = scalarWordCurvatureSup S act B i r :=
    ContinuousMap.norm_eq_iSup_norm (C.curry r)
  refine ⟨?_, fun r hr x => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact C.curry.continuous.norm.congr fun r => hnorm r
  · rw [← hnorm ⟨r, hr⟩]
    exact (Real.le_norm_self _).trans (ContinuousMap.norm_coe_le_norm (C.curry ⟨r, hr⟩) x)

private theorem terminalWord_integral_subinterval {s a t : ℝ} (hsa : s ≤ a) (hat : a ≤ t)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc s t)) (hn : ∀ r ∈ Icc s t, 0 ≤ f r) :
    (∫ r in a..t, f r) ≤ ∫ r in s..t, f r :=
  intervalIntegral.integral_mono_interval hsa hat le_rfl
    (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => hn r (Ioc_subset_Icc_self hr))
    (hf.intervalIntegrable_of_Icc (hsa.trans hat))

/-- Internal (integrated curvature rate bounds after scaling the time weights). -/
theorem terminalWord_scaled_curvature_rates {s a t : ℝ} (hsa : s ≤ a) (hat : a < t)
    (c : ℕ → ℝ → ℝ) (hc : ∀ i, ContinuousOn (c i) (Icc s t)) (hn : ∀ i r, 0 ≤ c i r)
    (k : ℕ) :
    let N := Real.sqrt (∫ r in s..t, (r - s) * c 0 r ^ 2) +
      ∑ i ∈ Finset.Ico 1 (k + 1), (∫ r in s..t, Real.sqrt (r - s) ^ i * c i r)
    let ρ := (1 + N)⁻¹ ^ 2 / ((k : ℝ) + 1)
    0 ≤ N ∧ 0 < ρ ∧ (k : ℝ) * ρ ≤ 1 ∧
      (∫ r in a..t, (ρ * (r - a)) * c 0 r ^ 2) ≤ 1 ∧
      (∫ r in a..t, ∑ i ∈ Finset.Ico 1 (k + 1), Real.sqrt (ρ * (r - a)) ^ i * c i r) ≤ k := by
  intro N ρ
  let J := ∫ r in s..t, (r - s) * c 0 r ^ 2
  let H (i : ℕ) := ∫ r in s..t, Real.sqrt (r - s) ^ i * c i r
  let scale := (1 + N)⁻¹
  have hSub := Icc_subset_Icc_left (b := t) hsa
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg (hsa.trans hat.le) fun r hr =>
    mul_nonneg (sub_nonneg.mpr hr.1) (sq_nonneg _)
  have hH (i : ℕ) : 0 ≤ H i := intervalIntegral.integral_nonneg (hsa.trans hat.le) fun r _ =>
    mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (hn i r)
  have hN : 0 ≤ N := add_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun i _ => hH i)
  have hScale : 0 < scale := inv_pos.mpr (by positivity)
  have hScale₁ : scale ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hScaleN : scale * N ≤ 1 := by
    dsimp only [scale]; rw [inv_mul_eq_div]; exact (div_le_one (by positivity)).mpr (by linarith)
  have hρ : 0 < ρ := by change 0 < scale ^ 2 / ((k : ℝ) + 1); positivity
  have hρscale : ρ ≤ scale ^ 2 := div_le_self (sq_nonneg _) (by
    linarith [Nat.cast_nonneg (α := ℝ) k])
  have hρk : (k : ℝ) * ρ ≤ 1 := calc
    _ ≤ ((k : ℝ) + 1) * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ.le
    _ = scale ^ 2 := by change ((k : ℝ) + 1) * (scale ^ 2 / ((k : ℝ) + 1)) = _; field_simp
    _ ≤ 1 := pow_le_one₀ hScale.le hScale₁
  have hscale (r : ℝ) (hr : r ∈ Icc a t) : ρ * (r - a) ≤ scale ^ 2 * (r - s) :=
    mul_le_mul hρscale (by linarith) (sub_nonneg.mpr hr.1) (sq_nonneg _)
  refine ⟨hN, hρ, hρk, ?_, ?_⟩
  · have hF : ContinuousOn (fun r => (r - s) * c 0 r ^ 2) (Icc s t) :=
      (continuousOn_id.sub continuousOn_const).mul ((hc 0).pow 2)
    have hLocal : ContinuousOn (fun r => (ρ * (r - a)) * c 0 r ^ 2) (Icc a t) :=
      ((continuousOn_id.sub continuousOn_const).const_mul _).mul (((hc 0).mono hSub).pow 2)
    calc
      _ ≤ ∫ r in a..t, scale ^ 2 * ((r - s) * c 0 r ^ 2) := by
        refine intervalIntegral.integral_mono_on hat.le (hLocal.intervalIntegrable_of_Icc hat.le)
          (((hF.mono hSub).const_mul _).intervalIntegrable_of_Icc hat.le) fun r hr => ?_
        exact (mul_le_mul_of_nonneg_right (hscale r hr) (sq_nonneg _)).trans_eq (by ring)
      _ ≤ scale ^ 2 * J := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (terminalWord_integral_subinterval hsa hat.le hF
          (fun r hr => mul_nonneg (sub_nonneg.mpr hr.1) (sq_nonneg _))) (sq_nonneg _)
      _ ≤ 1 := by
        have h := (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => hH i)) : Real.sqrt J ≤ N)
          hScale.le).trans hScaleN
        simpa only [mul_pow, Real.sq_sqrt hJ, one_pow] using
          pow_le_pow_left₀ (mul_nonneg hScale.le (Real.sqrt_nonneg J)) h 2
  · have hF (i : ℕ) : ContinuousOn (fun r => Real.sqrt (r - s) ^ i * c i r) (Icc s t) :=
      ((Real.continuous_sqrt.comp_continuousOn (continuousOn_id.sub continuousOn_const)).pow i).mul
        (hc i)
    have hLocal (i : ℕ) : ContinuousOn (fun r => Real.sqrt (ρ * (r - a)) ^ i * c i r) (Icc a t) :=
      ((Real.continuous_sqrt.comp_continuousOn
        ((continuousOn_id.sub continuousOn_const).const_mul _)).pow i).mul ((hc i).mono hSub)
    rw [intervalIntegral.integral_finsetSum fun i _ => (hLocal i).intervalIntegrable_of_Icc hat.le]
    calc
      _ ≤ ∑ i ∈ Finset.Ico 1 (k + 1), (1 : ℝ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi₀ : i ≠ 0 := Nat.ne_of_gt (Finset.mem_Ico.mp hi).1
        have hHi : H i ≤ N := (Finset.single_le_sum (fun l _ => hH l) hi).trans
          (le_add_of_nonneg_left (Real.sqrt_nonneg _))
        calc
          _ ≤ ∫ r in a..t, scale * (Real.sqrt (r - s) ^ i * c i r) := by
            refine intervalIntegral.integral_mono_on hat.le
              ((hLocal i).intervalIntegrable_of_Icc hat.le)
              ((((hF i).mono hSub).const_mul scale).intervalIntegrable_of_Icc hat.le) fun r hr => ?_
            have hS : Real.sqrt (ρ * (r - a)) ≤ scale * Real.sqrt (r - s) := by
              apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hScale.le (Real.sqrt_nonneg _))).mp
              rw [mul_pow, Real.sq_sqrt (mul_nonneg hρ.le (sub_nonneg.mpr hr.1)),
                Real.sq_sqrt (sub_nonneg.mpr (hsa.trans hr.1))]
              exact hscale r hr
            have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hS i
            rw [mul_pow] at hpow
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (hpow.trans (mul_le_mul_of_nonneg_right (pow_le_of_le_one hScale.le hScale₁ hi₀)
                (pow_nonneg (Real.sqrt_nonneg _) _))) (hn i r)
          _ ≤ scale * H i := by
            rw [intervalIntegral.integral_const_mul]
            refine mul_le_mul_of_nonneg_left (terminalWord_integral_subinterval hsa hat.le
              (hF i) fun r _ => mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (hn i r)) hScale.le
          _ ≤ 1 := (mul_le_mul_of_nonneg_left hHi hScale.le).trans hScaleN
      _ = _ := by simp

/-- Internal (order-dependent budget for the integrated weighted rates). -/
@[expose] noncomputable def terminalWordRateBudget (k : ℕ) : ℝ :=
  let M := 2 * (4 : ℝ) ^ k
  (k : ℝ) * (M ^ 2 + 2 * M * k)

private theorem terminalWordEnergy_le_flat (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {s a t T : ℝ} (hs : 0 < s) (hsa : s < a) (hat : a < t) (ht : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u : ℝ → Torus2 → OneFormVal E}
    (hu : IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc a t) u)
    (x : Torus2) (k : ℕ) :
    let c := scalarWordCurvatureSup S act B
    let N := scalarTerminalWordCurvatureControl S act B s t (k + 1)
    let ρ := (1 + N)⁻¹ ^ 2 / ((k : ℝ) + 1)
    0 ≤ N ∧ (ρ * (t - a)) ^ k * covariantWordEnergy (oneFormAct act) (B t) (u t) k x ≤
      Real.exp (4 * (∫ r in a..t, c 0 r) + terminalWordRateBudget k) *
        (∫ z, torusHeatKernel (t - a) (x - z) * ‖u a z‖ ^ 2) := by
  intro c N ρ
  let act₁ := oneFormAct act
  let e (j : ℕ) (r : ℝ) := covariantWordEnergy act₁ (B r) (u r) j
  let P := terminalWordEnergySum e a ρ k
  let M := 2 * (4 : ℝ) ^ k
  let R (r : ℝ) := ∑ i ∈ Finset.Ico 1 (k + 1), Real.sqrt (ρ * (r - a)) ^ i * c i r
  let α (r : ℝ) := 4 * c 0 r + (k : ℝ) * (M ^ 2 * (ρ * (r - a)) * c 0 r ^ 2 + 2 * M * R r)
  have hBs : ContDiffOn ℝ (⊤ : ℕ∞) (curvedWordLift B) (Icc s t ×ˢ univ) :=
    hB.1.mono (fun _ hp => ⟨⟨hs.trans_le hp.1.1, hp.1.2.trans ht⟩, hp.2⟩)
  have hSub := Icc_subset_Icc_left (b := t) hsa.le
  have hBa : ContDiffOn ℝ (⊤ : ℕ∞) (curvedWordLift B) (Icc a t ×ˢ univ) :=
    hBs.mono (prod_mono hSub subset_rfl)
  have hC (i : ℕ) := terminalWord_curvature_profile S act (hsa.trans hat) hBs i
  have hc (i : ℕ) (r : ℝ) : 0 ≤ c i r := Real.iSup_nonneg fun _ => norm_nonneg _
  obtain ⟨hN, hρ, hρk, hSq, hR⟩ := terminalWord_scaled_curvature_rates hsa.le hat c
    (fun i => (hC i).1) hc k
  have he (j : ℕ) : ContDiffOn ℝ (⊤ : ℕ∞) (curvedWordLift (e j)) (Icc a t ×ˢ univ) :=
    contDiffOn_terminalWord_energy act₁ hat hBa hu.1 j
  have hP : ContDiffOn ℝ 2 (curvedWordLift P) (Icc a t ×ˢ univ) := by
    have hweight : ContDiff ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => ρ * (p.1 - a)) :=
      contDiff_const.mul (contDiff_fst.sub contDiff_const)
    change ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) =>
      ∑ j ∈ Finset.range (k + 1), (ρ * (p.1 - a)) ^ j * e j p.1 (torusProj p.2)) _
    exact ContDiffOn.sum fun j _ => (hweight.pow j).contDiffOn.mul ((he j).of_le (by simp))
  have hRcont : ContinuousOn R (Icc a t) := continuousOn_finsetSum _ fun i _ =>
    ((Real.continuous_sqrt.comp_continuousOn
      ((continuousOn_id.sub continuousOn_const).const_mul _)).pow i).mul ((hC i).1.mono hSub)
  have hSqcont : ContinuousOn (fun r => (ρ * (r - a)) * c 0 r ^ 2) (Icc a t) :=
    ((continuousOn_id.sub continuousOn_const).const_mul _).mul (((hC 0).1.mono hSub).pow 2)
  have hα : ContinuousOn α (Icc a t) := by
    simpa only [α, Pi.add_def, mul_assoc] using (((hC 0).1.mono hSub).const_mul 4).add
      (((hSqcont.const_mul (M ^ 2)).add (hRcont.const_mul (2 * M))).const_mul (k : ℝ))
  have hde (r : ℝ) (hr : r ∈ Ioo a t) (z : Torus2) :
      ∃ p, HasDerivAt (fun v => P v z) p r ∧ p - flatLap (P r) z ≤ α r * P r z := by
    let W (j : ℕ) := covariantWordForcingWork S act₁ (B r) (u r) j z +
      ((covariantDerivativeWords j).map fun w =>
        inner ℝ (covariantDerivativeWord act₁ (B r) (u r) w z)
          (curvaturePotentialWordForcing S act (B r) (u r) w z)).sum
    have hr' := Ioo_subset_Icc_self hr
    have hA := contDiff_torusLift_slice (f := B) hBa hr'
    have hu' := contDiff_torusLift_slice (f := u) hu.1 hr'
    refine terminalWord_weighted_differential_le hr.1 hρ.le hρk e W (fun i => c i r)
      (fun j => covariantWordEnergy_nonneg _ _ _ _ _) (fun i => hc i r)
      (fun j => (contDiff_torusLift_slice (f := e j) (he j) hr').of_le (by simp))
      (fun j => terminalWord_energy_deriv S act hLie hSkew (hs.trans hsa) hat ht hB hu hr z j)
      (fun j => ?_)
    refine (curvedWord_forcingWork_le S act hLie (B r) (u r) hA hu' j z).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((hC i).2 r (hSub hr') z) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hInt : (∫ r in a..t, α r) ≤ 4 * (∫ r in a..t, c 0 r) + terminalWordRateBudget k := by
    have hI₀ := ((hC 0).1.mono hSub).intervalIntegrable_of_Icc (μ := volume) hat.le
    have hI₁ := hSqcont.intervalIntegrable_of_Icc (μ := volume) hat.le
    have hI₂ := hRcont.intervalIntegrable_of_Icc (μ := volume) hat.le
    have hαeq : α = fun r => 4 * c 0 r + (k : ℝ) *
        (M ^ 2 * ((ρ * (r - a)) * c 0 r ^ 2) + (2 * M) * R r) := by
      funext r
      dsimp only [α]
      ring
    rw [hαeq, intervalIntegral.integral_add (hI₀.const_mul 4)
        (((hI₁.const_mul (M ^ 2)).add (hI₂.const_mul (2 * M))).const_mul (k : ℝ)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hI₁.const_mul (M ^ 2)) (hI₂.const_mul (2 * M)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    change 4 * _ + (k : ℝ) * (M ^ 2 * _ + 2 * M * _) ≤ 4 * _ + (k : ℝ) * (M ^ 2 + 2 * M * k)
    have hM : 0 ≤ M := by dsimp [M]; positivity
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg k))
    · exact mul_le_of_le_one_right (sq_nonneg _) hSq
    · exact mul_le_mul_of_nonneg_left hR (mul_nonneg zero_le_two hM)
  have hzero (z : Torus2) : P a z = ‖u a z‖ ^ 2 := by
    unfold P terminalWordEnergySum
    rw [sub_self, mul_zero, Finset.sum_eq_single 0]
    · simp [e, covariantWordEnergy, covariantDerivativeWords, covariantDerivativeWord]
    · intro j _ hj; rw [zero_pow hj, zero_mul]
    · simp
  refine ⟨hN, (terminalWordEnergySum_single (e := e) (mul_nonneg hρ.le (sub_nonneg.2 hat.le))
    le_rfl x (fun j => covariantWordEnergy_nonneg _ _ _ _ _)).trans ?_⟩
  refine (terminalWord_flat_comparison hat hP hα hde x).trans ?_
  simp only [hzero]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hInt) (integral_nonneg fun z =>
    mul_nonneg (torusHeatKernel_pos (sub_pos.mpr hat) _).le (sq_nonneg _))

/-- Internal (semigroup identity for the two flat heat kernel factors). -/
theorem terminalWord_heat_convolution {d e : ℝ} (hd : 0 < d) (he : 0 < e)
    (x y : Torus2) :
    (∫ z, torusHeatKernel e (x - z) * torusHeatKernel d (z - y)) =
      torusHeatKernel (d + e) (x - y) := by
  rw [← integral_add_right_eq_self
    (fun z : Torus2 => torusHeatKernel e (x - z) * torusHeatKernel d (z - y)) y]
  calc
    _ = ∫ z, torusHeatKernel d z * torusHeatKernel e ((x - y) - z) := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [add_sub_cancel_right, mul_comm]
      congr 1
      abel_nf
    _ = _ := integral_torusHeatKernel_mul_sub hd he (x - y)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Internal (bound the convolution of squared column data with the flat heat kernel). -/
theorem terminalWord_convolution_sq_le {d e D J : ℝ} (hd : 0 < d) (he : 0 < e)
    {u : Torus2 → E} (hu : Continuous u) {v : ℝ} (x y : Torus2)
    (hU : ∀ z, ‖u z‖ ≤ Real.exp J * torusHeatKernel d (z - y) * v)
    (hSup : ∀ z, torusHeatKernel d z ≤ D) :
    (∫ z, torusHeatKernel e (x - z) * ‖u z‖ ^ 2) ≤
      (Real.exp J) ^ 2 * D * v ^ 2 * torusHeatKernel (d + e) (x - y) := by
  let f (z : Torus2) := torusHeatKernel e (x - z)
  let g (z : Torus2) := torusHeatKernel d (z - y)
  let C := (Real.exp J) ^ 2 * D * v ^ 2
  have hf : Continuous f :=
    (continuous_torusHeatKernel he).comp (continuous_const.sub continuous_id)
  have hg : Continuous g :=
    (continuous_torusHeatKernel hd).comp (continuous_id.sub continuous_const)
  have hF (z : Torus2) : 0 ≤ f z := (torusHeatKernel_pos he _).le
  have hG (z : Torus2) : 0 ≤ g z := (torusHeatKernel_pos hd _).le
  calc
    _ ≤ ∫ z, C * (f z * g z) := by
      refine integral_mono
        ((hf.mul (hu.norm.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _))
        (((hf.mul hg).const_mul C).integrable_of_hasCompactSupport (.of_compactSpace _)) fun z => ?_
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hU z) 2
      change f z * ‖u z‖ ^ 2 ≤ C * (f z * g z)
      refine (mul_le_mul_of_nonneg_left hsq (hF z)).trans ?_
      have hprod : g z ^ 2 ≤ D * g z := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hSup _) (hG z)
      calc
        _ = f z * ((Real.exp J) ^ 2 * v ^ 2 * g z ^ 2) := by ring
        _ ≤ f z * ((Real.exp J) ^ 2 * v ^ 2 * (D * g z)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod (by positivity)) (hF z)
        _ = _ := by dsimp only [C]; ring
    _ = _ := by
      rw [integral_const_mul,
        show (∫ z, f z * g z) = _ from terminalWord_heat_convolution hd he x y]

/-- Internal (square of the terminal Gaussian exponential). -/
theorem terminalWord_gaussian_sq {d : ℝ} (hd : 0 < d) (x y : Torus2) :
    (Real.exp (-(dist x y) ^ 2 / (16 * d))) ^ 2 =
      Real.exp (-‖x - y‖ ^ 2 / (8 * d)) := by
  rw [pow_two, ← Real.exp_add, dist_eq_norm]
  congr 1
  field_simp [ne_of_gt hd]
  ring

/-- Internal (prefactor of the terminal Gaussian for an order-`k` column). -/
@[expose] noncomputable def terminalWordGaussianConstant (D : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (Real.exp (terminalWordRateBudget k) * (2 * D ^ 2) * (2 * ((k : ℝ) + 1)) ^ k)

private theorem terminalWord_column_le_gaussian (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) {D : ℝ} (hD : 0 < D)
    (hFlat : ∀ {d : ℝ}, 0 < d → d ≤ 1 → ∀ z : Torus2,
      torusHeatKernel d z ≤ D * Real.exp (-‖z‖ ^ 2 / (8 * d)) / d)
    {s t T : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T) (hlag : t - s ≤ 1)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {K : OperatorKernel (OneFormVal E)} (hK : IsCovHeatKernelCurv S act T B K)
    (w : List (Fin 2)) (x y : Torus2) (v : OneFormVal E) :
    let a := (s + t) / 2
    let d := t - s
    let N := scalarTerminalWordCurvatureControl S act B s t (w.length + 1)
    let I := ∫ r in a..t, scalarWordCurvatureSup S act B 0 r
    let J := 2 * ‖act.toContinuousBilinearMap‖ *
      (∫ r in s..a, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖)
    ‖covariantDerivativeWord (oneFormAct act) (B t) (fun z => K s y t z v) w x‖ ≤
      (terminalWordGaussianConstant D w.length * Real.exp (J + 2 * I) * (1 + N) ^ w.length *
        (Real.exp (-(dist x y) ^ 2 / (16 * d)) / Real.sqrt d ^ (w.length + 2))) * ‖v‖ := by
  intro a d N I J
  let k := w.length
  let u (r : ℝ) (z : Torus2) := K s y r z v
  let Q := Real.exp (-(dist x y) ^ 2 / (16 * d))
  let U := ‖covariantDerivativeWord (oneFormAct act) (B t) (u t) w x‖
  let C := terminalWordGaussianConstant D k
  let Z := terminalWordRateBudget k
  have hd : 0 < d := sub_pos.mpr hst
  have hsa : s < a := by dsimp [a]; linarith
  have hat : a < t := by dsimp [a]; linarith
  have hBa : ContDiffOn ℝ (⊤ : ℕ∞) (curvedWordLift B) (Icc a T ×ˢ univ) :=
    hB.1.mono (fun _ hp => ⟨⟨(hs.trans hsa).trans_le hp.1.1, hp.1.2⟩, hp.2⟩)
  have hu : IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc a t) u :=
    isClassicalSolOn_isCovHeatKernelCurv_column S act hSkew hs hsa hat ht hBa hK y v
  obtain ⟨hN, hLoc⟩ := terminalWordEnergy_le_flat S act hLie hSkew hs hsa hat ht hB hu x k
  have hA : 0 < 1 + N := by positivity
  let η := ((1 + N)⁻¹ ^ 2 / ((k : ℝ) + 1)) * (t - a)
  have hη : 0 < η := by dsimp [η]; positivity
  have hηeq : η = d / ((2 * ((k : ℝ) + 1)) * (1 + N) ^ 2) := by
    have hLag : t - a = d / 2 := by dsimp only [a, d]; ring
    dsimp only [η]
    rw [hLag]
    have hk : 0 < (k : ℝ) + 1 := by positivity
    field_simp [hA.ne', hk.ne']
  have hWord : η ^ k * U ^ 2 ≤ Real.exp (4 * I + Z) *
      (∫ z, torusHeatKernel (t - a) (x - z) * ‖u a z‖ ^ 2) :=
    (mul_le_mul_of_nonneg_left (norm_sq_covariantDerivativeWord_le_energy _ _ _ x w)
      (pow_nonneg hη.le _)).trans hLoc
  have hJ : (∫ r in s..a, ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) ≤ J := by
    have hBs : ContDiffOn ℝ 1 (curvedWordLift B) (Icc s a ×ˢ univ) :=
      (hB.1.of_le (by simp)).mono
        (fun _ hp => ⟨⟨hs.trans_le hp.1.1, hp.1.2.trans (hat.le.trans ht)⟩, hp.2⟩)
    have hF : Continuous (fun p : Icc s a × Torus2 => curvature S (B p.1) p.2) :=
      continuous_pi fun i => continuous_pi fun j =>
        continuous_torusLift_slab (f := fun r z => curvature S (B r) z i j)
          (contDiffOn_curvature_torusLift S hsa (m := 0) hBs i j).continuousOn
    let F : C(Icc s a × Torus2, 𝔤) :=
      ⟨fun p => curvature S (B p.1) p.2 0 1, (continuous_apply 1).comp
        ((continuous_apply 0).comp hF)⟩
    let potentialSeminormedGroup : SeminormedAddCommGroup (OneFormVal E →L[ℝ] OneFormVal E) :=
      ContinuousLinearMap.toSeminormedAddCommGroup
    let R : C(Icc s a × Torus2, OneFormVal E →L[ℝ] OneFormVal E) :=
      ⟨fun p => curvatureHeatPotential S act (B p.1) p.2,
        ((curvatureHeatAction act).continuous.comp hF).const_smul (2 : ℝ)⟩
    have hR : ContinuousOn (fun r => ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖)
        (Icc s a) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hNorm : Continuous (fun r : Icc s a => ‖R.curry r‖) := R.curry.continuous.norm
      exact hNorm.congr fun r => ContinuousMap.norm_eq_iSup_norm (R.curry r)
    have hFc : ContinuousOn (fun r => ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) (Icc s a) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hNorm : Continuous (fun r : Icc s a => ‖F.curry r‖) := F.curry.continuous.norm
      exact hNorm.congr fun r => ContinuousMap.norm_eq_iSup_norm (F.curry r)
    dsimp only [J]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hsa.le (hR.intervalIntegrable_of_Icc hsa.le)
      ((hFc.const_mul _).intervalIntegrable_of_Icc hsa.le) fun r hr => ?_
    rw [show (⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) = ‖F.curry ⟨r, hr⟩‖ from
      (ContinuousMap.norm_eq_iSup_norm (F.curry ⟨r, hr⟩)).symm]
    exact ciSup_le fun z => (norm_curvatureHeatPotential_le_component S act (B r) z).trans
      (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (F.curry ⟨r, hr⟩) z)
        (by positivity))
  have hU (z : Torus2) : ‖u a z‖ ≤ Real.exp J * torusHeatKernel (a - s) (z - y) * ‖v‖ := by
    have hDom := norm_isCovHeatKernelCurv_le_torusHeatKernel S act hSkew
      (hB.1.of_le (by simp)) hK hs hsa (hat.le.trans ht) y z
    exact ((K s y a z).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (hDom.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hJ)
        (torusHeatKernel_pos (sub_pos.mpr hsa) _).le)) (norm_nonneg _))
  have he : 0 < a - s := sub_pos.mpr hsa
  have heq : a - s = d / 2 := by dsimp only [a, d]; ring
  have hSup (z : Torus2) : torusHeatKernel (a - s) z ≤ 2 * D / d := calc
    _ ≤ D * Real.exp (-‖z‖ ^ 2 / (8 * (a - s))) / (a - s) :=
      hFlat he (by linarith) z
    _ ≤ D / (a - s) := by
      have h : Real.exp (-‖z‖ ^ 2 / (8 * (a - s))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sq_nonneg ‖z‖)) (by positivity))
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hD.le h) he.le
    _ = _ := by rw [heq]; field_simp [hd.ne']
  have hUc : Continuous (u a) := continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice (f := u) hu.1 (left_mem_Icc.mpr hat.le)).continuous
  have hI := terminalWord_convolution_sq_le he (sub_pos.mpr hat) hUc x y hU hSup
  rw [show a - s + (t - a) = d by dsimp only [d]; ring] at hI
  have hGauss : torusHeatKernel d (x - y) ≤ D * Q ^ 2 / d := by
    rw [terminalWord_gaussian_sq hd x y]
    exact hFlat hd hlag (x - y)
  have hpre := hWord.trans (mul_le_mul_of_nonneg_left hI (Real.exp_nonneg _))
  have hsq : η ^ k * U ^ 2 ≤
      Real.exp (4 * I + Z) * ((Real.exp J) ^ 2 * (2 * D / d) * ‖v‖ ^ 2 * (D * Q ^ 2 / d)) :=
    hpre.trans (by gcongr)
  change U ≤ (C * Real.exp (J + 2 * I) * (1 + N) ^ k * (Q / Real.sqrt d ^ (k + 2))) * ‖v‖
  have hC₀ : 0 ≤ C := Real.sqrt_nonneg _
  have hQ₀ : 0 ≤ Q := Real.exp_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  apply le_of_mul_le_mul_left _ (pow_pos hη k)
  refine hsq.trans_eq ?_
  have hC : C ^ 2 = Real.exp Z * (2 * D ^ 2) * (2 * ((k : ℝ) + 1)) ^ k := by
    dsimp only [C, terminalWordGaussianConstant, Z]
    exact Real.sq_sqrt (by positivity)
  have hExp : (Real.exp (J + 2 * I)) ^ 2 * Real.exp Z =
      Real.exp (4 * I + Z) * (Real.exp J) ^ 2 := by
    simp only [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hSqrt : (Real.sqrt d ^ (k + 2)) ^ 2 = d ^ (k + 2) := by
    rw [← pow_mul, Nat.mul_comm (k + 2) 2, pow_mul, Real.sq_sqrt hd.le]
  rw [hηeq]
  simp only [mul_pow, div_pow, hC, hSqrt, ← mul_assoc, ← hExp]
  simp only [← pow_mul (1 + N) 2 k, Nat.mul_comm 2 k]
  have hk : 0 < (k : ℝ) + 1 := by positivity
  rw [pow_add d k 2]
  field_simp [hd.ne', hk.ne', hA.ne']
  ring

omit [FiniteDimensional ℝ 𝔤] in
private theorem mixedKernelRow_terminal_eq (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (K : OperatorKernel E) (T s t : ℝ) (y : Torus2)
    (w : List (Fin 2)) (x : Torus2) :
    mixedKernelRow act B K T (w.map some) [] 0 s y t x =
      covariantDerivativeKernelWord act (B t) (K s y t) w x := by
  change spaceTimeDerivativeWord (kernelTerminalAction act) B T (K s y) (w.map some) t x = _
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    simp only [List.map_cons, spaceTimeDerivativeWord, covariantDerivativeKernelWord]
    rw [funext ih]
    rfl

/-- Internal (transfer of the two terminal exponential losses to the Gronwall factor). -/
theorem terminalWord_exp_le_gronwall (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {s a t : ℝ} (hsa : s ≤ a) (hat : a ≤ t)
    {C₀ : ℝ} (hC₀ : 8 * ‖act.toContinuousBilinearMap‖ ≤ C₀) :
    let I := ∫ r in a..t, scalarWordCurvatureSup S act B 0 r
    let J := 2 * ‖act.toContinuousBilinearMap‖ *
      (∫ r in s..a, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖)
    ENNReal.ofReal (Real.exp (J + 2 * I)) ≤
      gronwallFactor C₀ (fun r => curvature S (B r)) s t := by
  intro I J
  let F (r : ℝ) := curvature S (B r)
  have hJ := ofReal_exp_curvature01_le_gronwallFactor S B
    (c := 2 * ‖act.toContinuousBilinearMap‖) (by positivity) hsa
  have hI := ofReal_exp_le_gronwallFactor_of_le S B
    (fun r z => scalarWordCurvatureRate S act (B r) 0 z)
    (c := 2) (K := 4 * ‖act.toContinuousBilinearMap‖) (by norm_num) (by positivity) hat
    (fun r z => by
      simp only [scalarWordCurvatureRate, covariantWordEnergy, covariantDerivativeWords,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        covariantDerivativeWord, Real.sqrt_sq_eq_abs, abs_norm]
      rw [Real.norm_of_nonneg (by positivity)])
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have hCoeff : 2 * ‖act.toContinuousBilinearMap‖ ≤ 8 * ‖act.toContinuousBilinearMap‖ := by
    linarith [norm_nonneg act.toContinuousBilinearMap]
  have hJ' : ENNReal.ofReal (Real.exp J) ≤ gronwallFactor C₀ F s a :=
    hJ.trans (gronwallFactor_mono_const (hCoeff.trans hC₀) F s a)
  have hI' : ENNReal.ofReal (Real.exp (2 * I)) ≤ gronwallFactor C₀ F a t := by
    refine hI.trans (gronwallFactor_mono_const ?_ F a t)
    convert hC₀ using 1
    ring
  exact (mul_le_mul' hJ' hI').trans_eq (gronwallFactor_mul_split C₀ F hsa hat)

/-- Internal (A1).
TeX L4350–4354, L4492–4593 (route of `exists_isCovHeatKernelCurv_terminalWord_gaussian`,
general skew Lie action, curvature norm on `[s, t]` instead of `[0, T]`). -/
theorem exists_isCovHeatKernelCurv_terminalWord_gaussian_local
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ,
      ∃ C : ℝ, 0 < C ∧ ∀ {B : ℝ → Torus2 → OneFormVal 𝔤} {T s t : ℝ}
        {K : OperatorKernel (OneFormVal E)}, IsYMFlowOn S (Ioc 0 T) B →
        IsCovHeatKernelCurv S act T B K →
        0 < s → s < t → t ≤ T → t - s ≤ 1 →
        ∀ (w : List (Fin 2)), w.length = j → ∀ y x : Torus2,
          ENNReal.ofReal ‖covariantDerivativeKernelWord (oneFormAct act) (B t) (K s y t) w x‖ ≤
            ENNReal.ofReal C * gronwallFactor C₀ (fun r => curvature S (B r)) s t *
              (1 + curvNorm S B (fun r => curvature S (B r)) s t j) ^ j *
              ENNReal.ofReal ((t - s) ^ (-((j : ℝ) + 2) / 2) *
                Real.exp (-(c * dist x y ^ 2 / (t - s)))) := by
  obtain ⟨D, hD, hFlat⟩ := exists_torusHeatKernel_le_gaussian_of_le_one
  let D₀ := max 1 (4 * ‖act.toContinuousBilinearMap‖)
  have hD₀ : 0 < D₀ := zero_lt_one.trans_le (le_max_left _ _)
  filter_upwards [eventually_ge_atTop (8 * ‖act.toContinuousBilinearMap‖)] with C₀ hC₀
  refine ⟨(by positivity : 0 ≤ 8 * ‖act.toContinuousBilinearMap‖).trans hC₀,
    1 / 16, by norm_num, fun j => ?_⟩
  let C := terminalWordGaussianConstant D j
  have hC : 0 < C := Real.sqrt_pos.2 (by positivity)
  refine ⟨C * D₀ ^ j, mul_pos hC (pow_pos hD₀ _), ?_⟩
  intro B T s t K hB hK hs hst ht hlag w hw y x
  let d := t - s
  let a := (s + t) / 2
  let N := scalarTerminalWordCurvatureControl S act B s t (j + 1)
  let I := ∫ r in a..t, scalarWordCurvatureSup S act B 0 r
  let J := 2 * ‖act.toContinuousBilinearMap‖ *
    (∫ r in s..a, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖)
  let G := Real.exp (-(dist x y) ^ 2 / (16 * d)) / Real.sqrt d ^ (j + 2)
  let F (r : ℝ) := curvature S (B r)
  let M := curvNorm S B F s t j
  have hd : 0 < d := sub_pos.mpr hst
  have hN : 0 ≤ N := (exists_terminal_window_scalarWordCurvatureRate_le S act
    hB hs hst ht (j + 1)).1
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hA : ContDiff ℝ (⊤ : ℕ∞) (B t ∘ torusProj) :=
    contDiff_torusLift_slice (f := B) hB.1 ⟨hs.trans hst, ht⟩
  have hSmooth : IsPositiveGapSmooth K T := hK.1
  have hKs : ContDiff ℝ (⊤ : ℕ∞) (K s y t ∘ torusProj) := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective y
    exact hSmooth.comp_contDiff
      (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
      (fun _ => ⟨hs, hst, ht⟩)
  have hnorm : ‖covariantDerivativeKernelWord (oneFormAct act) (B t) (K s y t) w x‖ ≤
      C * Real.exp (J + 2 * I) * (1 + N) ^ j * G := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [covariantDerivativeKernelWord_apply_of_contDiff _ hA hKs]
    have h := terminalWord_column_le_gaussian S act hLie hSkew hD hFlat hs hst ht hlag hB hK w x y v
    simpa only [hw, C, N, I, J, G, a, d] using h
  have hNnorm : ENNReal.ofReal N ≤ ENNReal.ofReal D₀ * M := by
    have h := ofReal_scalarTerminalWordCurvatureControl_le_curvNorm_of_isYMFlowOn S act
      hB hs hst ht (j + 1)
    rw [Nat.add_sub_cancel] at h
    exact h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl)
  have hPoly : 1 + ENNReal.ofReal N ≤ ENNReal.ofReal D₀ * (1 + M) := by
    rw [mul_add, mul_one]
    have hOne : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal D₀ :=
      ENNReal.ofReal_le_ofReal (le_max_left _ _)
    rw [ENNReal.ofReal_one] at hOne
    exact add_le_add hOne hNnorm
  have hGr : ENNReal.ofReal (Real.exp (J + 2 * I)) ≤ gronwallFactor C₀ F s t :=
    terminalWord_exp_le_gronwall S act B (by dsimp [a]; linarith) (by dsimp [a]; linarith) hC₀
  have hGexpr : G = (t - s) ^ (-((j : ℝ) + 2) / 2) *
      Real.exp (-((1 / 16 : ℝ) * dist x y ^ 2 / (t - s))) := by
    have hp : -((j : ℝ) + 2) / 2 = -((1 / 2 : ℝ) * ((j + 2 : ℕ) : ℝ)) := by
      push_cast
      ring
    have harg : -((1 / 16 : ℝ) * dist x y ^ 2 / d) = -(dist x y) ^ 2 / (16 * d) := by ring_nf
    change Real.exp _ / Real.sqrt d ^ (j + 2) = d ^ (-((j : ℝ) + 2) / 2) * Real.exp _
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hd.le, hp, Real.rpow_neg hd.le, harg,
      div_eq_mul_inv, mul_comm]
  rw [← hGexpr]
  calc
    _ ≤ ENNReal.ofReal (C * Real.exp (J + 2 * I) * (1 + N) ^ j * G) :=
      ENNReal.ofReal_le_ofReal hnorm
    _ = ENNReal.ofReal C * ENNReal.ofReal (Real.exp (J + 2 * I)) *
        (1 + ENNReal.ofReal N) ^ j * ENNReal.ofReal G := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C * Real.exp (J + 2 * I) * (1 + N) ^ j),
        ENNReal.ofReal_mul (by positivity : 0 ≤ C * Real.exp (J + 2 * I)),
        ENNReal.ofReal_mul hC.le, ENNReal.ofReal_pow (by positivity : 0 ≤ 1 + N),
        ENNReal.ofReal_add zero_le_one hN, ENNReal.ofReal_one]
    _ ≤ ENNReal.ofReal C * gronwallFactor C₀ F s t *
        (ENNReal.ofReal D₀ * (1 + M)) ^ j * ENNReal.ofReal G := by gcongr
    _ = _ := by
      change _ = ENNReal.ofReal (C * D₀ ^ j) * gronwallFactor C₀ F s t *
        (1 + M) ^ j * ENNReal.ofReal G
      rw [mul_pow, ← ENNReal.ofReal_pow hD₀.le, ENNReal.ofReal_mul hC.le]
      ac_rfl

/-- TeX L4350–4358 and L4530–4593. Close the terminal word energy induction using the potential
Leibniz formula, then transfer its local rates to the frozen curvature norm. -/
theorem exists_isCovHeatKernelCurv_terminalWord_gaussian (S : YMHSetting n 𝔤 V)
    :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ,
      ∃ C : ℝ, 0 < C ∧ ∀ {B : ℝ → Torus2 → OneFormVal 𝔤} {T s t : ℝ}
        {K : OperatorKernel (OneFormVal 𝔤)}, IsYMFlowOn S (Ioc 0 T) B →
        IsCovHeatKernelCurv S S.bracket T B K →
        0 < s → s < t → t ≤ T → t - s ≤ 1 →
        ∀ (w : List (Fin 2)), w.length = j → ∀ y x : Torus2,
        ‖mixedKernelRow (oneFormAct S.bracket) B K T (w.map some) [] 0 s y t x‖ₑ ≤
          mixedLagGaussianBound S B T C₀ C c s t j 0 y x := by
  filter_upwards [exists_isCovHeatKernelCurv_terminalWord_gaussian_local S S.bracket
    S.bracket_act S.inner_bracket_left] with C₀ h
  obtain ⟨hC₀, c, hc, h⟩ := h
  refine ⟨hC₀, c, hc, fun j => ?_⟩
  obtain ⟨C, hC, h⟩ := h j
  refine ⟨C, hC, ?_⟩
  intro B T s t K hB hK hs hst ht hlag w hw y x
  rw [mixedKernelRow_terminal_eq, ← ofReal_norm, mixedLagGaussianBound,
    max_eq_left (Nat.zero_le j), add_zero]
  simp only [Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, one_mul]
  refine (h hB hK hs hst ht hlag w hw y x).trans ?_
  have hM := curvNorm_mono_interval S B (fun r => curvature S (B r)) hs.le ht j
  gcongr

/-- Internal (L4350–4354 and L4859, terminal words for the adjoint carrier).
Use `exists_curvatureKernel_closed_source_joint` together with
`exists_isCovHeatKernelCurv_terminalWord_gaussian`. Compare the Gronwall factors
before passing the bound to the closed source trace. -/
theorem eventually_exists_curvatureKernel_closed_source_terminalWord_gaussian
    (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ,
      ∃ C : ℝ, 0 < C ∧ ∀ {a b T : ℝ}, 0 < a → a < b → b ≤ T → b ≤ 1 →
        ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T) B →
        ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
          IsCovHeatKernelCurv S S.bracket T B q →
          ∀ K : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤,
            ContDiffOn ℝ (⊤ : ℕ∞)
              (fun p : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
                K p.1 (torusProj p.2.1) (torusProj p.2.2)) (Icc 0 a ×ˢ univ) →
            (∀ r ∈ Ioc 0 a, ∀ y x, K r y x = q r y b x) →
            ∀ (y x : Torus2) (w : List (Fin 2)), w.length = k →
              ENNReal.ofReal
                  ‖covariantDerivativeKernelWord (oneFormAct S.bracket) (B b) (K 0 y) w x‖ ≤
                ENNReal.ofReal C * gronwallFactor C₀ (fun r => curvature S (B r)) 0 b *
                (1 + curvNorm S B (fun r => curvature S (B r)) 0 T k) ^ k *
                ENNReal.ofReal (b ^ (-((k : ℝ) + 2) / 2) *
                  Real.exp (-(c * dist x y ^ 2 / b))) := by
  filter_upwards [exists_isCovHeatKernelCurv_terminalWord_gaussian S] with C₀ hC₀
  obtain ⟨hC₀, c, hc, hbound⟩ := hC₀
  refine ⟨c, hc, fun k => ?_⟩
  obtain ⟨C, hC, hbound⟩ := hbound k
  refine ⟨C, hC, ?_⟩
  intro a b T ha hab hbT hb₁ B hB q hq K hK hAgree y x w hw
  have hb := ha.trans hab
  have hB' : IsYMFlowOn S (Ioc 0 T) B :=
    ⟨hB.1.mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl),
      fun r hr => hB.2 r (interior_mono Ioc_subset_Icc_self hr)⟩
  let act := oneFormAct S.bracket
  let F (r : ℝ) := curvature S (B r)
  let P := (1 + curvNorm S B F 0 T k) ^ k
  let G (d : ℝ) := d ^ (-((k : ℝ) + 2) / 2) * Real.exp (-(c * dist x y ^ 2 / d))
  let R (r : ℝ) := ENNReal.ofReal C * gronwallFactor C₀ F 0 b * P * ENNReal.ofReal (G (b - r))
  let L (r : ℝ) := covariantDerivativeKernelWord act (B b) (K r y) w x
  have hRow (r : ℝ) (hr : r ∈ Ioc 0 a) : ENNReal.ofReal ‖L r‖ ≤ R r := by
    have h := hbound hB' hq hr.1 (hr.2.trans_lt hab) hbT (by linarith [hr.1]) w hw y x
    rw [mixedKernelRow_terminal_eq, ← ofReal_norm] at h
    simp only [mixedLagGaussianBound, max_eq_left (Nat.zero_le k), Nat.add_zero, Nat.cast_zero,
      neg_zero, zero_div, Real.rpow_zero, one_mul] at h
    change ENNReal.ofReal ‖covariantDerivativeKernelWord act (B b) (K r y) w x‖ ≤ R r
    rw [show K r y = q r y b from funext (hAgree r hr y)]
    exact h.trans (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl
      (gronwallFactor_mono_interval hC₀ F hr.1.le le_rfl)) le_rfl) le_rfl)
  have hLag : Tendsto (fun r : ℝ => b - r) (𝓝[Ioc 0 a] 0) (𝓝 b) := by
    have h : Continuous (fun r : ℝ => b - r) := continuous_const.sub continuous_id
    simpa only [sub_zero] using
      (h.continuousAt (x := 0)).continuousWithinAt (s := Ioc 0 a).tendsto
  have hExp : ContinuousAt (fun d : ℝ => -(c * dist x y ^ 2 / d)) b :=
    (continuousAt_const.div continuousAt_id hb.ne').neg
  have hG : ContinuousAt G b :=
    (Real.continuousAt_rpow_const _ _ (Or.inl hb.ne')).mul
      (Real.continuous_exp.continuousAt.comp hExp)
  have hGb : 0 < G b := mul_pos (Real.rpow_pos_of_pos hb _) (Real.exp_pos _)
  have hRlim : Tendsto R (𝓝[Ioc 0 a] 0) (𝓝 (R 0)) := by
    simpa only [R, sub_zero, Function.comp_apply] using
      ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C * gronwallFactor C₀ F 0 b * P)
        ((ENNReal.continuous_ofReal.tendsto (G b)).comp (hG.tendsto.comp hLag))
        (Or.inl (ENNReal.ofReal_pos.mpr hGb).ne')
  have hA : ContDiff ℝ (⊤ : ℕ∞) (B b ∘ torusProj) :=
    contDiff_torusLift_slice (f := B) hB.1 ⟨hb.le, hbT⟩
  obtain ⟨η, hη⟩ := torusProj_surjective y
  have hSlice : ContDiffOn ℝ (⊤ : ℕ∞) (curvedWordLift (fun r => K r y))
      (Icc 0 a ×ˢ univ) := by
    rw [← hη]
    exact hK.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn
      (fun _ hp => ⟨hp.1, mem_univ _⟩)
  have hApply (r : ℝ) (hr : r ∈ Icc 0 a) (v : OneFormVal 𝔤) :
      L r v = covariantDerivativeWord act (B b) (fun z => K r y z v) w x :=
    covariantDerivativeKernelWord_apply_of_contDiff act hA
      (contDiff_torusLift_slice (f := fun r => K r y) hSlice hr) w x v
  have hConst : ContDiffOn ℝ (⊤ : ℕ∞) (curvedWordLift (fun _ => B b))
      (Icc 0 a ×ˢ univ) := (hA.comp contDiff_snd).contDiffOn
  have hNear : NeBot (𝓝[Ioc 0 a] (0 : ℝ)) := by rw [nhdsWithin_Ioc_eq_nhdsGT ha]; infer_instance
  have hColumn (v : OneFormVal 𝔤) : ENNReal.ofReal ‖L 0 v‖ ≤ R 0 * ENNReal.ofReal ‖v‖ := by
    let u (r : ℝ) (z : Torus2) := K r y z v
    have hu : ContDiffOn ℝ (⊤ : ℕ∞) (curvedWordLift u) (Icc 0 a ×ˢ univ) :=
      hSlice.clm_apply contDiffOn_const
    have hWord := contDiffOn_covariantDerivativeWord act ha (B := fun _ => B b) (u := u)
      hConst hu w
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    have hCont : ContinuousOn (fun r => covariantDerivativeWord act (B b) (u r) w (torusProj ξ))
        (Icc 0 a) := hWord.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hr => ⟨hr, mem_univ _⟩)
    have hLim := (hCont 0 ⟨le_rfl, ha.le⟩).tendsto.mono_left
      (nhdsWithin_mono _ Ioc_subset_Icc_self)
    rw [hApply 0 ⟨le_rfl, ha.le⟩ v]
    refine le_of_tendsto_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hLim.norm)
      (ENNReal.Tendsto.mul_const hRlim (Or.inr ENNReal.ofReal_ne_top)) ?_
    filter_upwards [eventually_mem_nhdsWithin (s := Ioc 0 a)] with r hr
    change ENNReal.ofReal ‖covariantDerivativeWord act (B b) (fun z => K r y z v) w
      (torusProj ξ)‖ ≤ R r * ENNReal.ofReal ‖v‖
    rw [← hApply r (Ioc_subset_Icc_self hr) v]
    have h := ENNReal.ofReal_le_ofReal ((L r).le_opNorm v)
    rw [ENNReal.ofReal_mul (norm_nonneg (L r))] at h
    exact h.trans (mul_le_mul' (hRow r hr) le_rfl)
  suffices ENNReal.ofReal ‖L 0‖ ≤ R 0 by simpa only [R, sub_zero] using this
  by_cases hR : R 0 = ⊤
  · rw [hR]
    exact le_top
  rw [← ENNReal.ofReal_toReal hR]
  apply ENNReal.ofReal_le_ofReal
  refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun v => ?_
  have hv := hColumn v
  rw [← ENNReal.ofReal_toReal hR, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hv
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hv

end YangMillsGlobal.Proofs

end
