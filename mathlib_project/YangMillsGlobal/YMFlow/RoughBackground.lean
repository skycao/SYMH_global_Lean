module

public import YangMillsGlobal.Frozen.Heat.CovLapCurv
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.FlowCalculus
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! # The DeTurck equation relative to a smooth Yang–Mills background -/

public section

open Set
open scoped ContDiff

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The covariant divergence of a one-form perturbation, with the sign used
in the DeTurck term. -/
@[expose] noncomputable def backgroundCovDivergence (S : YMHSetting n 𝔤 V)
    (B u : Torus2 → OneFormVal 𝔤) (x : Torus2) : 𝔤 :=
  ∑ j, covD S.bracket B j (fun y => u y j) x

/-- The right-hand side at the perturbed connection in the background
DeTurck gauge. The inner divergence uses the background connection. -/
@[expose] noncomputable def backgroundDeturckRhs (S : YMHSetting n 𝔤 V)
    (B u : Torus2 → OneFormVal 𝔤) (x : Torus2) : OneFormVal 𝔤 :=
  -covDivCurvature S (B + u) x + WithLp.toLp 2 fun i =>
    covD S.bracket (B + u) i (backgroundCovDivergence S B u) x

/-- The quadratic and cubic force after linearizing the background DeTurck
equation. Each first derivative uses the background connection. -/
@[expose] noncomputable def backgroundDeturckForce (S : YMHSetting n 𝔤 V)
    (B u : Torus2 → OneFormVal 𝔤) (x : Torus2) : OneFormVal 𝔤 :=
  WithLp.toLp 2 fun i => ∑ j,
    ((2 : ℝ) • S.bracket (u x j) (covD S.bracket B j (fun y => u y i) x) -
      S.bracket (u x j) (covD S.bracket B i (fun y => u y j) x) +
      S.bracket (u x j) (S.bracket (u x j) (u x i)))

private theorem covD_add_lifted (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤)
    {f g : Torus2 → 𝔤} (hf : Differentiable ℝ (f ∘ torusProj))
    (hg : Differentiable ℝ (g ∘ torusProj)) (i : Fin 2) (x : Torus2) :
    covD S.bracket A i (f + g) x = covD S.bracket A i f x + covD S.bracket A i g x := by
  simp only [covD, torusPartial_add_lift hf hg, Pi.add_apply, map_add]
  abel

private theorem covD_neg_lifted (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤)
    (f : Torus2 → 𝔤) (i : Fin 2) (x : Torus2) :
    covD S.bracket A i (-f) x = -covD S.bracket A i f x := by
  simp only [covD, torusPartial, Pi.neg_apply, deriv.fun_neg, map_neg, neg_add]

private theorem covD_sub_lifted (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤)
    {f g : Torus2 → 𝔤} (hf : Differentiable ℝ (f ∘ torusProj))
    (hg : Differentiable ℝ (g ∘ torusProj)) (i : Fin 2) (x : Torus2) :
    covD S.bracket A i (f - g) x = covD S.bracket A i f x - covD S.bracket A i g x := by
  rw [sub_eq_add_neg, covD_add_lifted S A hf (show Differentiable ℝ ((-g) ∘ torusProj) from hg.neg),
    covD_neg_lifted, ← sub_eq_add_neg]

private theorem backgroundDeturck_component (S : YMHSetting n 𝔤 V)
    {B u : Torus2 → OneFormVal 𝔤} (hB : ContDiff ℝ 2 (B ∘ torusProj))
    (hu : ContDiff ℝ 2 (u ∘ torusProj)) (i j : Fin 2) (x : Torus2) :
    covD S.bracket (B + u) j (fun y => curvature S (B + u) y j i) x +
        covD S.bracket (B + u) i (covD S.bracket B j (fun y => u y j)) x =
      covD S.bracket B j (fun y => curvature S B y j i) x +
        covD S.bracket B j (covD S.bracket B j (fun y => u y i)) x +
        (2 : ℝ) • S.bracket (curvature S B x i j) (u x j) +
        ((2 : ℝ) • S.bracket (u x j) (covD S.bracket B j (fun y => u y i) x) -
          S.bracket (u x j) (covD S.bracket B i (fun y => u y j) x) +
          S.bracket (u x j) (S.bracket (u x j) (u x i))) := by
  let U (k : Fin 2) (y : Torus2) := u y k
  let F (y : Torus2) := curvature S B y j i
  let D (l k : Fin 2) := covD S.bracket B l (U k)
  let Q (y : Torus2) := S.bracket (U j y) (U i y)
  let F' (y : Torus2) := curvature S (B + u) y j i
  have hU (k : Fin 2) : ContDiff ℝ 2 (U k ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) k).contDiff.comp hu
  have hBd (k : Fin 2) : Differentiable ℝ (fun y => B (torusProj y) k) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) k).differentiable.comp
      (hB.differentiable (by norm_num))
  have hUd (k : Fin 2) : Differentiable ℝ (U k ∘ torusProj) :=
    (hU k).differentiable (by norm_num)
  have hCF := contDiff_curvature S (m := 1) (A := B)
    (by simpa only [one_add_one_eq_two] using hB) j i
  have hF : Differentiable ℝ (F ∘ torusProj) := hCF.differentiable (by norm_num)
  have hD (l k : Fin 2) : Differentiable ℝ (D l k ∘ torusProj) :=
    (contDiff_covD_comp_torusProj S.bracket (m := 1) (hB.of_le (by norm_num))
      (by simpa only [one_add_one_eq_two] using hU k) l).differentiable (by norm_num)
  have hQ : Differentiable ℝ (Q ∘ torusProj) :=
    (S.bracket.toContinuousBilinearMap.differentiable.comp (hUd j)).clm_apply (hUd i)
  have hForm : F' = F + (D j i - D i j) + Q :=
    funext fun y => curvature_add_connection S hBd hUd y j i
  have hFsum : Differentiable ℝ ((F + (D j i - D i j)) ∘ torusProj) :=
    hF.add ((hD j i).sub (hD i j))
  have hDsub : Differentiable ℝ ((D j i - D i j) ∘ torusProj) := (hD j i).sub (hD i j)
  have hBracket : covD S.bracket B j Q x =
      S.bracket (D j j x) (U i x) + S.bracket (U j x) (D j i x) :=
    covD_bracket_apply S B (hUd j) (hUd i) j x
  have hComm := covD_commutator_eq_bracket_curvature S B hBd (U j) (hU j) j i x
  have hSwap : covD S.bracket B j (D i j) x =
      covD S.bracket B i (D j j) x + S.bracket (curvature S B x j i) (U j x) := by
    have h := sub_eq_iff_eq_add.mp hComm
    simpa only [D, add_comm] using h
  change covD S.bracket (B + u) j F' x + covD S.bracket (B + u) i (D j j) x =
    covD S.bracket B j F x + covD S.bracket B j (D j i) x +
      (2 : ℝ) • S.bracket (curvature S B x i j) (U j x) +
      ((2 : ℝ) • S.bracket (U j x) (D j i x) - S.bracket (U j x) (D i j x) +
        S.bracket (U j x) (Q x))
  rw [covD_add_connection, covD_add_connection, hForm, covD_add_lifted S B hFsum hQ,
    covD_add_lifted S B hF hDsub, covD_sub_lifted S B (hD j i) (hD i j), hBracket, hSwap]
  simp only [Pi.add_apply, Pi.sub_apply, map_add, map_sub, two_smul]
  rw [S.bracket_swap (U i x) (D j j x), S.bracket_swap (u x j) (F x)]
  simp only [U, F, curvature_swap S B x i j, map_neg, neg_neg]
  rw [S.bracket_swap (u x j) (curvature S B x i j)]
  abel

/-- The background DeTurck right-hand side equals the background velocity,
the frozen curvature heat operator, and the quadratic/cubic perturbation
force. This is the equation used at TeX L6397–6403. -/
theorem backgroundDeturckRhs_eq (S : YMHSetting n 𝔤 V)
    {B u : Torus2 → OneFormVal 𝔤} (hB : ContDiff ℝ 2 (B ∘ torusProj))
    (hu : ContDiff ℝ 2 (u ∘ torusProj)) (x : Torus2) :
    backgroundDeturckRhs S B u x =
      -covDivCurvature S B x + covLapCurv S S.bracket B u x + backgroundDeturckForce S B u x := by
  apply PiLp.ext
  intro i
  let U (j : Fin 2) (y : Torus2) := u y j
  let D (j : Fin 2) := covD S.bracket B j (U j)
  have hD (j : Fin 2) : Differentiable ℝ (D j ∘ torusProj) := by
    have hU : ContDiff ℝ (1 + 1) (U j ∘ torusProj) :=
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp hu).of_le (by norm_num)
    have hC := contDiff_covD_comp_torusProj S.bracket (m := 1) (hB.of_le (by norm_num)) hU j
    exact hC.differentiable (by norm_num)
  have hDiv : covD S.bracket (B + u) i (backgroundCovDivergence S B u) x =
      ∑ j, covD S.bracket (B + u) i (D j) x := by
    rw [show backgroundCovDivergence S B u = D 0 + D 1 by
      funext y
      exact Fin.sum_univ_two _]
    rw [Fin.sum_univ_two, covD_add_lifted S _ (hD 0) (hD 1)]
  simp only [backgroundDeturckRhs, PiLp.add_apply, PiLp.neg_apply,
    covDivCurvature, neg_neg, hDiv, covLapCurv, covLapOneForm, PiLp.smul_apply, curvAct, covLap,
    backgroundDeturckForce, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [add_assoc] using backgroundDeturck_component S hB hu i j x

/-- At an interior time, subtracting the smooth background gives exactly
the curvature heat equation with the perturbation force. -/
theorem hasDerivAt_backgroundDeturck_iff (S : YMHSetting n 𝔤 V)
    {I : Set ℝ} {B u : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S I B)
    {t : ℝ} (ht : t ∈ interior I) (hu : ContDiff ℝ 2 (u t ∘ torusProj)) (x : Torus2) :
    HasDerivAt (fun s => B s x + u s x) (backgroundDeturckRhs S (B t) (u t) x) t ↔
      HasDerivAt (fun s => u s x)
        (covLapCurv S S.bracket (B t) (u t) x + backgroundDeturckForce S (B t) (u t) x) t := by
  have hSlice : ContDiff ℝ 2 (B t ∘ torusProj) :=
    contDiff_torus_slice (f := B) (hB.1.of_le (by simp)) (interior_subset ht)
  rw [backgroundDeturckRhs_eq S hSlice hu, add_assoc]
  constructor
  · intro h
    have hSub : ((fun s => B s x + u s x) - fun s => B s x) = fun s => u s x := by
      funext s
      exact add_sub_cancel_left (B s x) (u s x)
    simpa only [hSub, add_sub_cancel_left] using h.sub (hB.2 t ht x)
  · intro h
    exact (hB.2 t ht x).add h

private theorem norm_rough_bracket_le (S : YMHSetting n 𝔤 V) (a b : 𝔤) :
    ‖S.bracket a b‖ ≤ ‖S.bracket.toContinuousBilinearMap‖ * ‖a‖ * ‖b‖ := by
  let L := S.bracket.toContinuousBilinearMap
  change ‖L a b‖ ≤ ‖L‖ * ‖a‖ * ‖b‖
  exact ((L a).le_opNorm b).trans (mul_le_mul_of_nonneg_right (L.le_opNorm a) (norm_nonneg _))

omit [FiniteDimensional ℝ 𝔤] in
private theorem norm_oneForm_bounded {v : OneFormVal 𝔤} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ i, ‖v i‖ ≤ M) : ‖v‖ ≤ 2 * M := by
  rw [PiLp.norm_eq_of_L2, Real.sqrt_le_left (mul_nonneg (by norm_num) hM), Fin.sum_univ_two]
  have h0 := pow_le_pow_left₀ (norm_nonneg (v 0)) (h 0) 2
  have h1 := pow_le_pow_left₀ (norm_nonneg (v 1)) (h 1) 2
  nlinarith only [h0, h1, sq_nonneg M]

/-- The exact polynomial force has the spatial size used in the rough
DeTurck iteration. The constant depends only on the Lie bracket. -/
theorem exists_norm_backgroundDeturckForce_le (S : YMHSetting n 𝔤 V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B u : Torus2 → OneFormVal 𝔤) (x : Torus2) {M₀ M₁ : ℝ},
      ‖u x‖ ≤ M₀ →
      (∀ i j, ‖covD S.bracket B i (fun y => u y j) x‖ ≤ M₁) →
      ‖backgroundDeturckForce S B u x‖ ≤ C * (M₀ * M₁ + M₀ ^ 3) := by
  let L := ‖S.bracket.toContinuousBilinearMap‖
  have hL : 0 ≤ L := norm_nonneg S.bracket.toContinuousBilinearMap
  refine ⟨12 * L + 4 * L ^ 2,
    add_nonneg (mul_nonneg (by norm_num) hL) (mul_nonneg (by norm_num) (sq_nonneg L)), ?_⟩
  intro B u x M₀ M₁ h₀ h₁
  have hM₀ : 0 ≤ M₀ := (norm_nonneg _).trans h₀
  have hM₁ : 0 ≤ M₁ := (norm_nonneg _).trans (h₁ 0 0)
  have hComp (i : Fin 2) : ‖u x i‖ ≤ M₀ := (PiLp.norm_apply_le (u x) i).trans h₀
  let P := L * M₀ * M₁
  let Q := L * M₀ * (L * M₀ * M₀)
  have hP : 0 ≤ P := mul_nonneg (mul_nonneg hL hM₀) hM₁
  have hQ : 0 ≤ Q := mul_nonneg (mul_nonneg hL hM₀) (mul_nonneg (mul_nonneg hL hM₀) hM₀)
  have hBracket {a b : 𝔤} {M : ℝ} (ha : ‖a‖ ≤ M₀) (hb : ‖b‖ ≤ M) :
      ‖S.bracket a b‖ ≤ L * M₀ * M :=
    (norm_rough_bracket_le S a b).trans (mul_le_mul (mul_le_mul_of_nonneg_left ha hL) hb
      (norm_nonneg b) (mul_nonneg hL hM₀))
  let G (j i : Fin 2) :=
    (2 : ℝ) • S.bracket (u x j) (covD S.bracket B j (fun y => u y i) x) -
      S.bracket (u x j) (covD S.bracket B i (fun y => u y j) x) +
      S.bracket (u x j) (S.bracket (u x j) (u x i))
  have hTerm (j i : Fin 2) : ‖G j i‖ ≤ 2 * P + P + Q := by
    have h₁a : ‖(2 : ℝ) • S.bracket (u x j) (covD S.bracket B j (fun y => u y i) x)‖ ≤ 2 * P := by
      rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      exact mul_le_mul_of_nonneg_left (hBracket (hComp j) (h₁ j i)) zero_le_two
    exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add h₁a (hBracket (hComp j) (h₁ i j))))
        (hBracket (hComp j) (hBracket (hComp j) (hComp i))))
  have hSum (i : Fin 2) : ‖backgroundDeturckForce S B u x i‖ ≤ 2 * (2 * P + P + Q) := by
    change ‖∑ j, G j i‖ ≤ _
    rw [Fin.sum_univ_two, two_mul]
    exact (norm_add_le _ _).trans (add_le_add (hTerm 0 i) (hTerm 1 i))
  calc
    _ ≤ 2 * (2 * (2 * P + P + Q)) := norm_oneForm_bounded
      (mul_nonneg zero_le_two (add_nonneg (add_nonneg (mul_nonneg zero_le_two hP) hP) hQ)) hSum
    _ = 12 * L * (M₀ * M₁) + 4 * L ^ 2 * M₀ ^ 3 := by dsimp only [P, Q]; ring
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hM₀ _))
        (mul_nonneg (by norm_num) hL)) (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (mul_nonneg hM₀ hM₁)) (mul_nonneg (by norm_num) (sq_nonneg L)))

private theorem norm_bracket_of_norm_le (S : YMHSetting n 𝔤 V) {a b : 𝔤} {M N : ℝ}
    (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ N) :
    ‖S.bracket a b‖ ≤ ‖S.bracket.toContinuousBilinearMap‖ * M * N :=
  (norm_rough_bracket_le S a b).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left ha (norm_nonneg S.bracket.toContinuousBilinearMap)) hb
    (norm_nonneg b) (mul_nonneg (norm_nonneg S.bracket.toContinuousBilinearMap)
      ((norm_nonneg a).trans ha)))

private theorem covD_force_summand (S : YMHSetting n 𝔤 V) (B : Torus2 → OneFormVal 𝔤)
    {f g p q : Torus2 → 𝔤}
    (hf : Differentiable ℝ (f ∘ torusProj)) (hg : Differentiable ℝ (g ∘ torusProj))
    (hp : Differentiable ℝ (p ∘ torusProj)) (hq : Differentiable ℝ (q ∘ torusProj))
    (l : Fin 2) (x : Torus2) :
    let b (u v : Torus2 → 𝔤) (y : Torus2) := S.bracket (u y) (v y)
    let D := covD S.bracket B l
    D ((b f p + b f p) - b f q + b f (b f g)) x =
      (2 : ℝ) • (S.bracket (D f x) (p x) + S.bracket (f x) (D p x)) -
        (S.bracket (D f x) (q x) + S.bracket (f x) (D q x)) +
        (S.bracket (D f x) (b f g x) +
          S.bracket (f x) (S.bracket (D f x) (g x)) +
          S.bracket (f x) (S.bracket (f x) (D g x))) := by
  dsimp only
  let b (u v : Torus2 → 𝔤) (y : Torus2) := S.bracket (u y) (v y)
  have hbr {u v : Torus2 → 𝔤} (h₁ : Differentiable ℝ (u ∘ torusProj))
      (h₂ : Differentiable ℝ (v ∘ torusProj)) : Differentiable ℝ (b u v ∘ torusProj) :=
    (S.bracket.toContinuousBilinearMap.differentiable.comp h₁).clm_apply h₂
  have hp₁ := hbr hf hp
  have hq₁ := hbr hf hq
  have hNested := hbr hf (hbr hf hg)
  have hPair : Differentiable ℝ ((b f p + b f p) ∘ torusProj) := hp₁.add hp₁
  have hComb : Differentiable ℝ (((b f p + b f p) - b f q) ∘ torusProj) := hPair.sub hq₁
  rw [covD_add_lifted S B hComb hNested, covD_sub_lifted S B hPair hq₁,
    covD_add_lifted S B hp₁ hp₁]
  rw [covD_bracket_apply S B hf (hbr hf hg), covD_bracket_apply S B hf hg,
    covD_bracket_apply S B hf hp, covD_bracket_apply S B hf hq]
  simp only [two_smul, map_add]
  abel

/-- The covariant derivative of the force uses two derivatives of the
perturbation. The three monomials are the ones in the order-two bootstrap. -/
theorem exists_norm_covD_backgroundDeturckForce_le (S : YMHSetting n 𝔤 V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {B u : Torus2 → OneFormVal 𝔤},
      ContDiff ℝ 2 (B ∘ torusProj) → ContDiff ℝ 2 (u ∘ torusProj) →
      ∀ (x : Torus2) {M₀ M₁ M₂ : ℝ}, ‖u x‖ ≤ M₀ →
        (∀ i j, ‖covD S.bracket B i (fun y => u y j) x‖ ≤ M₁) →
        (∀ l i j, ‖covD S.bracket B l (covD S.bracket B i (fun y => u y j)) x‖ ≤ M₂) →
        ∀ l i, ‖covD S.bracket B l (fun y => backgroundDeturckForce S B u y i) x‖ ≤
          C * (M₁ ^ 2 + M₀ * M₂ + M₀ ^ 2 * M₁) := by
  let L := ‖S.bracket.toContinuousBilinearMap‖
  have hL : 0 ≤ L := norm_nonneg S.bracket.toContinuousBilinearMap
  have hC₁ : 0 ≤ 6 * L := mul_nonneg (by norm_num) hL
  have hC₂ : 0 ≤ 6 * L ^ 2 := mul_nonneg (by norm_num) (sq_nonneg L)
  refine ⟨6 * L + 6 * L ^ 2, add_nonneg hC₁ hC₂, ?_⟩
  intro B u hB hu x M₀ M₁ M₂ h₀ h₁ h₂ l i
  let U (k : Fin 2) (y : Torus2) := u y k
  let D (m : Fin 2) (f : Torus2 → 𝔤) := covD S.bracket B m f
  let b (f g : Torus2 → 𝔤) (y : Torus2) := S.bracket (f y) (g y)
  let F (j : Fin 2) := (b (U j) (D j (U i)) + b (U j) (D j (U i))) -
    b (U j) (D i (U j)) + b (U j) (b (U j) (U i))
  have hU (k : Fin 2) : ContDiff ℝ 2 (U k ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) k).contDiff.comp hu
  have hUd (j : Fin 2) : Differentiable ℝ (U j ∘ torusProj) :=
    (hU j).differentiable (by norm_num)
  have hDd (j k : Fin 2) : Differentiable ℝ (D j (U k) ∘ torusProj) :=
    (contDiff_covD_comp_torusProj S.bracket (m := 1) (hB.of_le (by norm_num))
      (by simpa only [one_add_one_eq_two] using hU k) j).differentiable (by norm_num)
  have hBr {f g : Torus2 → 𝔤} (hf : Differentiable ℝ (f ∘ torusProj))
      (hg : Differentiable ℝ (g ∘ torusProj)) : Differentiable ℝ (b f g ∘ torusProj) :=
    (S.bracket.toContinuousBilinearMap.differentiable.comp hf).clm_apply hg
  have hFd (j : Fin 2) : Differentiable ℝ (F j ∘ torusProj) :=
    (((hBr (hUd j) (hDd j i)).add (hBr (hUd j) (hDd j i))).sub
      (hBr (hUd j) (hDd i j))).add (hBr (hUd j) (hBr (hUd j) (hUd i)))
  have hF : (fun y => backgroundDeturckForce S B u y i) = F 0 + F 1 := by
    funext y
    change (∑ j, ((2 : ℝ) • b (U j) (D j (U i)) y - b (U j) (D i (U j)) y +
      b (U j) (b (U j) (U i)) y)) = _
    simp only [Fin.sum_univ_two, two_smul, F, Pi.add_apply, Pi.sub_apply]
  have hM₀ : 0 ≤ M₀ := (norm_nonneg _).trans h₀
  have hM₁ : 0 ≤ M₁ := (norm_nonneg _).trans (h₁ 0 0)
  have hM₂ : 0 ≤ M₂ := (norm_nonneg _).trans (h₂ 0 0 0)
  have hComp (j : Fin 2) : ‖U j x‖ ≤ M₀ := (PiLp.norm_apply_le (u x) j).trans h₀
  let P := L * M₁ ^ 2 + L * M₀ * M₂
  let Q := L ^ 2 * M₀ ^ 2 * M₁
  have hBracket₁ (j k m : Fin 2) :
      ‖S.bracket (D l (U j) x) (D m (U k) x) +
        S.bracket (U j x) (D l (D m (U k)) x)‖ ≤ P := by
    have hA := norm_bracket_of_norm_le S (h₁ l j) (h₁ m k)
    have hB' := norm_bracket_of_norm_le S (hComp j) (h₂ l m k)
    exact (norm_add_le _ _).trans (add_le_add (by simpa only [pow_two, mul_assoc] using hA) hB')
  have hBracket₂ (j : Fin 2) : ‖S.bracket (D l (U j) x) (b (U j) (U i) x)‖ ≤ Q := by
    refine (norm_bracket_of_norm_le S (h₁ l j)
      (norm_bracket_of_norm_le S (hComp j) (hComp i))).trans_eq ?_
    dsimp only [Q]
    ring
  have hBracket₃ (j : Fin 2) :
      ‖S.bracket (U j x) (S.bracket (D l (U j) x) (U i x))‖ ≤ Q := by
    refine (norm_bracket_of_norm_le S (hComp j)
      (norm_bracket_of_norm_le S (h₁ l j) (hComp i))).trans_eq ?_
    dsimp only [Q]
    ring
  have hBracket₄ (j : Fin 2) :
      ‖S.bracket (U j x) (S.bracket (U j x) (D l (U i) x))‖ ≤ Q := by
    refine (norm_bracket_of_norm_le S (hComp j)
      (norm_bracket_of_norm_le S (hComp j) (h₁ l i))).trans_eq ?_
    dsimp only [Q]
    ring
  have hForce (j : Fin 2) : ‖D l (F j) x‖ ≤ (2 * P + P) + (Q + Q + Q) := by
    change ‖covD S.bracket B l (F j) x‖ ≤ _
    rw [show F j = _ from rfl,
      covD_force_summand S B (hUd j) (hUd i) (hDd j i) (hDd i j) l x]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add ?_ (hBracket₁ j j i))) ((norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add (hBracket₂ j) (hBracket₃ j)))
          (hBracket₄ j))))
    rw [norm_smul, Real.norm_of_nonneg zero_le_two]
    exact mul_le_mul_of_nonneg_left (hBracket₁ j i j) zero_le_two
  rw [hF, covD_add_lifted S B (hFd 0) (hFd 1)]
  calc
    _ ≤ ((2 * P + P) + (Q + Q + Q)) + ((2 * P + P) + (Q + Q + Q)) :=
      (norm_add_le _ _).trans (add_le_add (hForce 0) (hForce 1))
    _ = 6 * L * (M₁ ^ 2 + M₀ * M₂) + 6 * L ^ 2 * (M₀ ^ 2 * M₁) := by
      dsimp only [P, Q]
      ring
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (mul_nonneg (sq_nonneg M₀) hM₁)) hC₁)
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
          (add_nonneg (sq_nonneg M₁) (mul_nonneg hM₀ hM₂))) hC₂)

end YangMillsGlobal

end
