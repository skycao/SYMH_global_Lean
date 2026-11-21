module

public import YangMillsGlobal.Frozen.InvNorm.CovDTwoForm
public import YangMillsGlobal.Frozen.Setting.Curvature
public import YangMillsGlobal.Frozen.Setting.TorusProj
public import YangMillsGlobal.Frozen.Setting.TwoFormNorm
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.FlowCalculus
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! # Comparing the curvature of a perturbed connection with its background -/

public section

open scoped ContDiff

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The independent component of the covariant curl of a connection perturbation. -/
@[expose] noncomputable def covariantCurl (S : YMHSetting n 𝔤 V)
    (B u : Torus2 → OneFormVal 𝔤) (x : Torus2) : 𝔤 :=
  covD S.bracket B 0 (fun y => u y 1) x - covD S.bracket B 1 (fun y => u y 0) x

/-- The two-dimensional curvature expansion around the background. -/
theorem curvature_zero_one_add_covariantCurl (S : YMHSetting n 𝔤 V)
    {B u : Torus2 → OneFormVal 𝔤}
    (hB : ∀ j, Differentiable ℝ (fun y => B (torusProj y) j))
    (hu : ∀ j, Differentiable ℝ (fun y => u (torusProj y) j)) (x : Torus2) :
    curvature S (B + u) x 0 1 =
      curvature S B x 0 1 + covariantCurl S B u x + S.bracket (u x 0) (u x 1) :=
  curvature_add_connection S hB hu x 0 1

private theorem torusPartial_sub_lift_of_differentiable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : Torus2 → E}
    (hf : Differentiable ℝ (f ∘ torusProj)) (hg : Differentiable ℝ (g ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    torusPartial j (f - g) x = torusPartial j f x - torusPartial j g x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have h := (hf y).hasFDerivAt.sub (hg y).hasFDerivAt
  change HasFDerivAt ((f - g) ∘ torusProj) _ y at h
  rw [torusPartial_torusProj h.differentiableAt, torusPartial_torusProj (hf y),
    torusPartial_torusProj (hg y), h.fderiv]
  rfl

private theorem covD_add_of_differentiable
    (S : YMHSetting n 𝔤 V) (B : Torus2 → OneFormVal 𝔤) {f g : Torus2 → 𝔤}
    (hf : Differentiable ℝ (f ∘ torusProj)) (hg : Differentiable ℝ (g ∘ torusProj))
    (i : Fin 2) (x : Torus2) :
    covD S.bracket B i (f + g) x = covD S.bracket B i f x + covD S.bracket B i g x := by
  simp only [covD, torusPartial_add_lift hf hg, Pi.add_apply, map_add]
  abel

private theorem covD_sub_of_differentiable
    (S : YMHSetting n 𝔤 V) (B : Torus2 → OneFormVal 𝔤) {f g : Torus2 → 𝔤}
    (hf : Differentiable ℝ (f ∘ torusProj)) (hg : Differentiable ℝ (g ∘ torusProj))
    (i : Fin 2) (x : Torus2) :
    covD S.bracket B i (f - g) x = covD S.bracket B i f x - covD S.bracket B i g x := by
  simp only [covD, torusPartial_sub_lift_of_differentiable hf hg, Pi.sub_apply, map_sub]
  abel

private theorem differentiable_covD_lift (S : YMHSetting n 𝔤 V)
    {B : Torus2 → OneFormVal 𝔤} {f : Torus2 → 𝔤}
    (hB : ∀ j, Differentiable ℝ (fun y => B (torusProj y) j))
    (hf : ContDiff ℝ 2 (f ∘ torusProj)) (j : Fin 2) :
    Differentiable ℝ (covD S.bracket B j f ∘ torusProj) :=
  (differentiable_torusPartial_lift hf j).add
    ((S.bracket.toContinuousBilinearMap.differentiable.comp (hB j)).clm_apply
      (hf.differentiable (by norm_num)))

/-- The derivative of the curl is the antisymmetric difference of the second derivatives. -/
theorem covD_covariantCurl (S : YMHSetting n 𝔤 V) {B u : Torus2 → OneFormVal 𝔤}
    (hB : ∀ j, Differentiable ℝ (fun y => B (torusProj y) j))
    (hu : ∀ j, ContDiff ℝ 2 (fun y => u (torusProj y) j)) (i : Fin 2) (x : Torus2) :
    covD S.bracket B i (covariantCurl S B u) x =
      covD S.bracket B i (covD S.bracket B 0 (fun y => u y 1)) x -
        covD S.bracket B i (covD S.bracket B 1 (fun y => u y 0)) x :=
  covD_sub_of_differentiable S B (differentiable_covD_lift S (f := fun y => u y 1) hB (hu 1) 0)
    (differentiable_covD_lift S (f := fun y => u y 0) hB (hu 0) 1) i x

/-- The first covariant derivative of curvature under a connection perturbation. -/
theorem covD_curvature_zero_one_add (S : YMHSetting n 𝔤 V)
    {B u : Torus2 → OneFormVal 𝔤}
    (hB : ContDiff ℝ 2 (B ∘ torusProj)) (hu : ContDiff ℝ 2 (u ∘ torusProj))
    (i : Fin 2) (x : Torus2) :
    covD S.bracket (B + u) i (fun y => curvature S (B + u) y 0 1) x =
      covD S.bracket B i (fun y => curvature S B y 0 1) x +
        covD S.bracket B i (covariantCurl S B u) x +
        (S.bracket (covD S.bracket B i (fun y => u y 0) x) (u x 1) +
          S.bracket (u x 0) (covD S.bracket B i (fun y => u y 1) x)) +
        S.bracket (u x i) (curvature S (B + u) x 0 1) := by
  have hBc (j : Fin 2) : Differentiable ℝ (fun y => B (torusProj y) j) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).differentiable.comp
      (hB.differentiable (by norm_num))
  have huc (j : Fin 2) : ContDiff ℝ 2 (fun y => u (torusProj y) j) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp hu
  have hud (j : Fin 2) : Differentiable ℝ (fun y => u (torusProj y) j) :=
    (huc j).differentiable (by norm_num)
  let F (y : Torus2) := curvature S B y 0 1
  let Q (y : Torus2) := S.bracket (u y 0) (u y 1)
  have hCF := contDiff_curvature S (A := B) (m := 1)
    (by simpa only [one_add_one_eq_two] using hB) 0 1
  have hF : Differentiable ℝ (F ∘ torusProj) := hCF.differentiable (by norm_num)
  have hCurl : Differentiable ℝ (covariantCurl S B u ∘ torusProj) :=
    (differentiable_covD_lift S (f := fun y => u y 1) hBc (huc 1) 0).sub
      (differentiable_covD_lift S (f := fun y => u y 0) hBc (huc 0) 1)
  have hQ : Differentiable ℝ (Q ∘ torusProj) :=
    (S.bracket.toContinuousBilinearMap.differentiable.comp (hud 0)).clm_apply (hud 1)
  have hEq : (fun y => curvature S (B + u) y 0 1) = F + covariantCurl S B u + Q :=
    funext (curvature_zero_one_add_covariantCurl S hBc hud)
  have hSum : Differentiable ℝ ((F + covariantCurl S B u) ∘ torusProj) := hF.add hCurl
  rw [covD_add_connection, hEq, covD_add_of_differentiable S B hSum hQ,
    covD_add_of_differentiable S B hF hCurl]
  change _ + covD S.bracket B i (fun y => S.bracket (u y 0) (u y 1)) x + _ = _
  rw [covD_bracket_apply S B (f := fun y => u y 0) (g := fun y => u y 1) (hud 0) (hud 1)]

private theorem norm_bracket_le_opNorm (S : YMHSetting n 𝔤 V) (X Y : 𝔤) :
    ‖S.bracket X Y‖ ≤ ‖S.bracket.toContinuousBilinearMap‖ * ‖X‖ * ‖Y‖ := by
  let C := S.bracket.toContinuousBilinearMap
  change ‖C X Y‖ ≤ ‖C‖ * ‖X‖ * ‖Y‖
  exact ((C X).le_opNorm Y).trans (mul_le_mul_of_nonneg_right (C.le_opNorm X) (norm_nonneg _))

/-- The pointwise curvature error is linear in the first covariant derivative
and quadratic in the perturbation. -/
theorem twoFormNorm_curvature_add_le (S : YMHSetting n 𝔤 V)
    {B u : Torus2 → OneFormVal 𝔤} {x : Torus2}
    (hB : ∀ j, Differentiable ℝ (fun y => B (torusProj y) j))
    (hu : ∀ j, Differentiable ℝ (fun y => u (torusProj y) j))
    {M₀ M₁ : ℝ} (h₀ : ‖u x‖ ≤ M₀)
    (h₁ : ∀ i j, ‖covD S.bracket B i (fun y => u y j) x‖ ≤ M₁) :
    twoFormNorm (curvature S (B + u) x) ≤
      twoFormNorm (curvature S B x) + 2 * M₁ + ‖S.bracket.toContinuousBilinearMap‖ * M₀ ^ 2 := by
  have hB₀ := (PiLp.norm_apply_le (u x) 0).trans h₀
  have hB₁ := (PiLp.norm_apply_le (u x) 1).trans h₀
  have hPos : 0 ≤ M₀ := (norm_nonneg _).trans h₀
  have hCurl : ‖covariantCurl S B u x‖ ≤ 2 * M₁ := by
    rw [covariantCurl, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h₁ 0 1) (h₁ 1 0))
  have hBr : ‖S.bracket (u x 0) (u x 1)‖ ≤ ‖S.bracket.toContinuousBilinearMap‖ * M₀ ^ 2 := by
    have hC := norm_nonneg S.bracket.toContinuousBilinearMap
    rw [pow_two, ← mul_assoc]
    exact (norm_bracket_le_opNorm S _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hB₀ hC) hB₁ (norm_nonneg _) (mul_nonneg hC hPos))
  rw [twoFormNorm_curvature_eq_norm, twoFormNorm_curvature_eq_norm,
    curvature_zero_one_add_covariantCurl S hB hu]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add le_rfl hCurl)) hBr)

/-- The frozen norm of differentiated curvature reduces to its independent
component, since the covariant derivative preserves antisymmetry. -/
theorem twoFormNorm_covDTwoForm_curvature_eq_norm (S : YMHSetting n 𝔤 V)
    (B : Torus2 → OneFormVal 𝔤) (i : Fin 2) (x : Torus2) :
    twoFormNorm (covDTwoForm S.bracket B i (curvature S B) x) =
      ‖covD S.bracket B i (fun y => curvature S B y 0 1) x‖ := by
  let D (j k : Fin 2) := covD S.bracket B i (fun y => curvature S B y j k) x
  have hDiag (j : Fin 2) : D j j = 0 := by
    simp [D, curvature_self, covD, torusPartial]
  have hSwap : D 1 0 = -D 0 1 := by
    simp [D, curvature_swap S B _ 0 1, covD, torusPartial, deriv.fun_neg, add_comm]
  change Real.sqrt ((1 / 2) * ∑ j : Fin 2, ∑ k : Fin 2, ‖D j k‖ ^ 2) = ‖D 0 1‖
  simp only [Fin.sum_univ_two, hDiag, hSwap, norm_zero, norm_neg]
  rw [show (1 / 2 : ℝ) * (0 ^ 2 + ‖D 0 1‖ ^ 2 + (‖D 0 1‖ ^ 2 + 0 ^ 2)) =
    ‖D 0 1‖ ^ 2 by ring]
  exact Real.sqrt_sq (norm_nonneg _)

/-- Bounds on the first two covariant derivatives control the differentiated
curvature error pointwise. The last term is the change of connection in the
outer derivative. -/
theorem twoFormNorm_covDTwoForm_curvature_add_le (S : YMHSetting n 𝔤 V)
    {B u : Torus2 → OneFormVal 𝔤} (hB : ContDiff ℝ 2 (B ∘ torusProj))
    (hu : ContDiff ℝ 2 (u ∘ torusProj)) (i : Fin 2) {x : Torus2}
    {M₀ M₁ M₂ : ℝ} (h₀ : ‖u x‖ ≤ M₀)
    (h₁ : ∀ l j, ‖covD S.bracket B l (fun y => u y j) x‖ ≤ M₁)
    (h₂ : ∀ l j k, ‖covD S.bracket B l (covD S.bracket B j (fun y => u y k)) x‖ ≤ M₂) :
    twoFormNorm (covDTwoForm S.bracket (B + u) i (curvature S (B + u)) x) ≤
      twoFormNorm (covDTwoForm S.bracket B i (curvature S B) x) + 2 * M₂ +
        (‖S.bracket.toContinuousBilinearMap‖ * M₁ * M₀ +
          ‖S.bracket.toContinuousBilinearMap‖ * M₀ * M₁) +
        ‖S.bracket.toContinuousBilinearMap‖ * M₀ * twoFormNorm (curvature S (B + u) x) := by
  let C := ‖S.bracket.toContinuousBilinearMap‖
  have hComp (j : Fin 2) : ‖u x j‖ ≤ M₀ := (PiLp.norm_apply_le (u x) j).trans h₀
  have hC : 0 ≤ C := norm_nonneg S.bracket.toContinuousBilinearMap
  have hM₀ : 0 ≤ M₀ := (norm_nonneg _).trans h₀
  have hM₁ : 0 ≤ M₁ := (norm_nonneg _).trans (h₁ 0 0)
  have hBd (j : Fin 2) : Differentiable ℝ (fun y => B (torusProj y) j) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).differentiable.comp
      (hB.differentiable (by norm_num))
  have huc (j : Fin 2) : ContDiff ℝ 2 (fun y => u (torusProj y) j) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp hu
  have hCurl : ‖covD S.bracket B i (covariantCurl S B u) x‖ ≤ 2 * M₂ := by
    rw [covD_covariantCurl S hBd huc, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h₂ i 0 1) (h₂ i 1 0))
  have hBr₁ : ‖S.bracket (covD S.bracket B i (fun y => u y 0) x) (u x 1)‖ ≤ C * M₁ * M₀ :=
    (norm_bracket_le_opNorm S _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (h₁ i 0) hC)
      (hComp 1) (norm_nonneg _) (mul_nonneg hC hM₁))
  have hBr₂ : ‖S.bracket (u x 0) (covD S.bracket B i (fun y => u y 1) x)‖ ≤ C * M₀ * M₁ :=
    (norm_bracket_le_opNorm S _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hComp 0) hC)
      (h₁ i 1) (norm_nonneg _) (mul_nonneg hC hM₀))
  have hBr₃ : ‖S.bracket (u x i) (curvature S (B + u) x 0 1)‖ ≤
      C * M₀ * ‖curvature S (B + u) x 0 1‖ :=
    (norm_bracket_le_opNorm S _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hComp i) hC) (norm_nonneg _))
  rw [twoFormNorm_covDTwoForm_curvature_eq_norm, twoFormNorm_covDTwoForm_curvature_eq_norm,
    covD_curvature_zero_one_add S hB hu, twoFormNorm_curvature_eq_norm]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl hCurl))
      ((norm_add_le _ _).trans (add_le_add hBr₁ hBr₂)))) hBr₃)

private theorem norm_le_of_weighted_norm_le {t a K N : ℝ} (ht : 0 < t)
    (h : t ^ a * N ≤ K) : N ≤ K * t ^ (-a) := by
  rw [Real.rpow_neg ht.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos ht a)]
  rwa [mul_comm]

private theorem mul_two_weighted_powers {t κ K : ℝ} (ht : 0 < t) (hK : 0 ≤ K)
    (hSmall : t ^ ((1 - κ) / 2) * K ≤ 1) (m : ℝ) :
    (K * t ^ (-(κ / 2))) * (K * t ^ (-((m + κ) / 2))) ≤ K * t ^ (-((m + 1 + κ) / 2)) := by
  have hFactor : 0 ≤ K * t ^ (-((m + 1 + κ) / 2)) :=
    mul_nonneg hK (Real.rpow_nonneg ht.le _)
  have hP : t ^ ((1 - κ) / 2) * t ^ (-((m + 1 + κ) / 2)) =
      t ^ (-(κ / 2)) * t ^ (-((m + κ) / 2)) := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]
    congr 1
    ring
  calc
    _ = (t ^ ((1 - κ) / 2) * K) * (K * t ^ (-((m + 1 + κ) / 2))) := by
      rw [show (t ^ ((1 - κ) / 2) * K) * (K * t ^ (-((m + 1 + κ) / 2))) =
        K ^ 2 * (t ^ ((1 - κ) / 2) * t ^ (-((m + 1 + κ) / 2))) by ring, hP]
      ring
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hSmall hFactor

/-- Under the short-time smallness condition, the weighted perturbation
bounds imply the two pointwise curvature comparisons. -/
theorem weighted_curvature_add_comparison (S : YMHSetting n 𝔤 V)
    {B u : Torus2 → OneFormVal 𝔤} (hB : ContDiff ℝ 2 (B ∘ torusProj))
    (hu : ContDiff ℝ 2 (u ∘ torusProj)) {t κ K : ℝ} (ht : 0 < t) (hK : 0 ≤ K)
    (hSmall : t ^ ((1 - κ) / 2) * K ≤ 1) {x : Torus2}
    (h₀ : t ^ (κ / 2) * ‖u x‖ ≤ K)
    (h₁ : ∀ i j, t ^ ((1 + κ) / 2) * ‖covD S.bracket B i (fun y => u y j) x‖ ≤ K)
    (h₂ : ∀ i j k, t ^ ((2 + κ) / 2) *
      ‖covD S.bracket B i (covD S.bracket B j (fun y => u y k)) x‖ ≤ K) :
    let C := ‖S.bracket.toContinuousBilinearMap‖
    twoFormNorm (curvature S (B + u) x) ≤
      twoFormNorm (curvature S B x) + (2 + C) * (K * t ^ (-((1 + κ) / 2))) ∧
    ∀ i, twoFormNorm (covDTwoForm S.bracket (B + u) i (curvature S (B + u)) x) ≤
      twoFormNorm (covDTwoForm S.bracket B i (curvature S B) x) +
        (2 + 4 * C + C ^ 2) * (K * t ^ (-((2 + κ) / 2))) +
        C * (K * t ^ (-(κ / 2))) * twoFormNorm (curvature S B x) := by
  let C := ‖S.bracket.toContinuousBilinearMap‖
  let M₀ := K * t ^ (-(κ / 2))
  let M₁ := K * t ^ (-((1 + κ) / 2))
  let M₂ := K * t ^ (-((2 + κ) / 2))
  have hM₀ : 0 ≤ M₀ := mul_nonneg hK (Real.rpow_nonneg ht.le _)
  have hC : 0 ≤ C := norm_nonneg S.bracket.toContinuousBilinearMap
  have h₀' : ‖u x‖ ≤ M₀ := norm_le_of_weighted_norm_le ht h₀
  have h₁' (i j : Fin 2) : ‖covD S.bracket B i (fun y => u y j) x‖ ≤ M₁ :=
    norm_le_of_weighted_norm_le ht (h₁ i j)
  have h₂' (i j k : Fin 2) :
      ‖covD S.bracket B i (covD S.bracket B j (fun y => u y k)) x‖ ≤ M₂ :=
    norm_le_of_weighted_norm_le ht (h₂ i j k)
  have hSq : M₀ ^ 2 ≤ M₁ := by
    simpa only [zero_add, pow_two, M₀, M₁] using mul_two_weighted_powers ht hK hSmall 0
  have hProd : M₀ * M₁ ≤ M₂ := by
    simpa only [one_add_one_eq_two, M₀, M₁, M₂] using mul_two_weighted_powers ht hK hSmall 1
  have hDiff {f : Torus2 → OneFormVal 𝔤} (hf : ContDiff ℝ 2 (f ∘ torusProj)) (j : Fin 2) :
      Differentiable ℝ (fun y => f (torusProj y) j) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).differentiable.comp
      (hf.differentiable (by norm_num))
  have hF : twoFormNorm (curvature S (B + u) x) ≤
      twoFormNorm (curvature S B x) + (2 + C) * M₁ := calc
    _ ≤ twoFormNorm (curvature S B x) + 2 * M₁ + C * M₀ ^ 2 :=
      twoFormNorm_curvature_add_le S (hDiff hB) (hDiff hu) h₀' h₁'
    _ ≤ twoFormNorm (curvature S B x) + 2 * M₁ + C * M₁ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hSq hC)
    _ = _ := by ring
  refine ⟨hF, fun i => ?_⟩
  let F := twoFormNorm (curvature S B x)
  let D := twoFormNorm (covDTwoForm S.bracket B i (curvature S B) x)
  calc
    _ ≤ D + 2 * M₂ + (C * M₁ * M₀ + C * M₀ * M₁) +
        C * M₀ * twoFormNorm (curvature S (B + u) x) :=
      twoFormNorm_covDTwoForm_curvature_add_le S hB hu i h₀' h₁' h₂'
    _ ≤ D + 2 * M₂ + (C * M₁ * M₀ + C * M₀ * M₁) + C * M₀ * (F + (2 + C) * M₁) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hF (mul_nonneg hC hM₀))
    _ = D + 2 * M₂ + (4 * C + C ^ 2) * (M₀ * M₁) + C * M₀ * F := by ring
    _ ≤ D + 2 * M₂ + (4 * C + C ^ 2) * M₂ + C * M₀ * F :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hProd
        (add_nonneg (mul_nonneg (by norm_num) hC) (sq_nonneg C)))) le_rfl
    _ = _ := by ring

end YangMillsGlobal

end
